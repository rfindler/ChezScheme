;; Compares $ssa with C schoolbook multiplication on random operands, and
;; reports how much of $ssa the cases have covered, if the build has the
;; coverage instrumentation.
;;
;; usage: scheme --script ssa-soak.ss [cases [seed]]
;;   with no cases, or 0, it runs until interrupted
;;   SOAK_SELFTEST=1 adds a multiplier that is sometimes wrong, to check
;;     that mismatches are reported
;;   SOAK_SSA=<file> tests the ssa defined in <file> instead of $ssa

(define args (command-line-arguments))
(define cases (if (pair? args) (string->number (car args)) 0))
(define seed
  (if (and (pair? args) (pair? (cdr args)))
      (string->number (cadr args))
      (let ([t (current-time)])
        (mod (+ (* (time-second t) 1000003) (time-nanosecond t)) (expt 2 32)))))

(define schoolbook* (foreign-procedure "(cs)mul" (scheme-object scheme-object) scheme-object))
(define ssa
  (let ([file (getenv "SOAK_SSA")])
    (if file
        (begin (load file) (top-level-value 'ssa))
        #%$ssa)))

;; ---- random choices ----

(define rng (make-pseudo-random-generator))
(pseudo-random-generator-seed! rng seed)
(define (random-below n) (pseudo-random-generator-next! rng n))
(define (one-in n) (= (random-below n) 0))
(define (random-between lo hi) (+ lo (random-below (+ (- hi lo) 1))))

;; ---- sizes ----

;; The sizes $ssa uses for 2^k pieces, copied from s/5_3.ss.
(define (ceiling-quotient a b) (quotient (+ a b -1) b))
(define (ring-bits k M)
  (let ([half-K (expt 2 (- k 1))])
    (* half-K (ceiling-quotient (+ (* 2 M) (* 2 k)) half-K))))
(define (ring-slack k M) (- (ring-bits k M) (+ (* 2 M) (* 2 k))))

;; A piece size where N has no room to spare, or has as much as rounding
;; N up to a multiple of K/2 can give it.
(define (extreme-slack-piece-bits k)
  (let* ([half-K (expt 2 (- k 1))]
         [candidates (filter (lambda (M)
                               (let ([slack (ring-slack k M)])
                                 (or (= slack 0) (= slack (- half-K 2)))))
                             (map add1 (iota (* 4 half-K))))])
    (list-ref candidates (random-below (length candidates)))))

(define (random-piece-bits k)
  (case (random-below 3)
    [(0) (random-between 1 4)]
    [(1) (random-between 1 (expt 2 (+ k 1)))]
    [else (extreme-slack-piece-bits k)]))

;; Lengths for x and y that add up to total.
(define (split total M)
  (case (random-below 4)
    [(0) (values (quotient total 2) (- total (quotient total 2)))]
    [(1) (let ([x (random-between 1 (- total 1))]) (values x (- total x)))]
    [(2) (let ([y (random-between 1 (min 64 (- total 1)))]) (values (- total y) y))]
    [else ; x is a whole number of pieces long, or one bit more or less
     (let* ([pieces (random-between 1 (max 1 (quotient total M)))]
            [x (max 1 (min (- total 1) (+ (* pieces M) (random-between -1 1))))])
       (values x (- total x)))]))

;; ---- operands ----

(define (all-ones n) (- (expt 2 n) 1))
(define (few-ones n)
  (let loop ([v 0] [count (random-below 4)])
    (if (or (= count 0) (= n 0))
        v
        (loop (bitwise-ior v (expt 2 (random-below n))) (- count 1)))))
(define (repeat block width n) ; block, repeated every width bits, cut to n bits
  (let loop ([v 0] [pos 0])
    (if (>= pos n)
        (bitwise-bit-field v 0 n)
        (loop (bitwise-ior v (ash block pos)) (+ pos width)))))
(define (piece-by-piece M n) ; each M-bit piece all ones, 0, 1, its top bit, or random
  (let loop ([v 0] [pos 0])
    (if (>= pos n)
        (bitwise-bit-field v 0 n)
        (loop (bitwise-ior v (ash (case (random-below 5)
                                    [(0) (all-ones M)]
                                    [(1) 0]
                                    [(2) 1]
                                    [(3) (expt 2 (- M 1))]
                                    [else (random-below (expt 2 M))])
                                  pos))
              (+ pos M)))))

(define (random-bits n M) ; any number below 2^n
  (case (random-below 6)
    [(0) (random-below (expt 2 n))]
    [(1) (all-ones n)]
    [(2) (bitwise-xor (all-ones n) (few-ones n))]
    [(3) (few-ones n)]
    [(4) (let ([width (* M (random-between 1 4))])
           (repeat (random-below (expt 2 width)) width n))]
    [else (piece-by-piece M n)]))

(define (random-operand n M) ; exactly n bits long, either sign
  (let ([x (+ (expt 2 (- n 1)) (random-bits (- n 1) M))])
    (if (one-in 2) x (- x))))

(define (related-to x)
  (case (random-below 4)
    [(0) x]
    [(1) (+ (- x 1) 1)] ; equal to x, but not the same object
    [(2) (- x)]
    [else (bitwise-xor x (expt 2 (random-below (max 1 (- (integer-length x) 1)))))]))

;; ---- cases ----

;; Returns x, y, and the k to pass to $ssa (#f to let $ssa choose).
;; k up to 9 with pieces of up to 2^(k+1) bits; rarely, k from 10 to 14
;; with pieces of 1 to 4 bits, which keeps those cases fast.
(define (random-case)
  (let* ([k (if (one-in 1000) (random-between 10 14) (random-between 1 9))]
         [K (expt 2 k)]
         [M (if (> k 9) (random-between 1 4) (random-piece-bits k))]
         [total (max 2 (- (* K M) (random-below (min K M))))])
    (assert (= (ceiling-quotient total K) M)) ; the piece size $ssa will use
    (let-values ([(xbits ybits) (split total M)])
      (let* ([x (random-operand xbits M)]
             [y (if (one-in 4) (related-to x) (random-operand ybits M))])
        (cond
          [(one-in 100) (values 0 y k)]
          [(one-in 100) (values x 0 k)]
          [else (values x y (if (one-in 4) #f k))])))))

;; Operands of 4,000 to 4,600 bigits, which * and $toom4 hand to $ssa.
(define (random-cutoff-case)
  (let ([M 256])
    (values (random-operand (* 32 (random-between 4000 4600)) M)
            (random-operand (* 32 (random-between 4000 4600)) M))))

;; Operands of 10,000 to 300,000 bigits, too long to check by schoolbook
;; multiplication.
(define (random-large-case)
  (let ([M 4096] [bigits (lambda () (* 10000 (expt 30 (/ (random-below 1001) 1000.))))])
    (values (random-operand (* 32 (exact (round (bigits)))) M)
            (random-operand (* 32 (exact (round (bigits)))) M))))

;; ---- checking ----

(define wrong-rng (make-pseudo-random-generator))
(define (sometimes-wrong* x y)
  (+ (schoolbook* x y) (if (= (pseudo-random-generator-next! wrong-rng 50) 0) 1 0)))

(define (multipliers k cutoff?)
  (append
   (list (cons '$ssa (lambda (x y) (if k (ssa x y k) (ssa x y)))))
   (if cutoff? (list (cons '* *) (cons '$toom4 #%$toom4)) '())
   (if (equal? (getenv "SOAK_SELFTEST") "1") (list (cons 'sometimes-wrong sometimes-wrong*)) '())))

(define mismatches 0)

(define (report case-number multiplier x y k expected got)
  (set! mismatches (+ mismatches 1))
  (let ([file (format "ssa-mismatch-~a-~a.ss" seed case-number)])
    (printf "MISMATCH from ~a in case ~a: x ~a bits, y ~a bits, k ~a; written to ~a\n"
            multiplier case-number (integer-length x) (integer-length y) k file)
    (with-output-to-file file
      (lambda ()
        (pretty-print `(define seed ,seed))
        (pretty-print `(define case-number ,case-number))
        (pretty-print `(define multiplier ',multiplier))
        (pretty-print `(define k ,k))
        (pretty-print `(define x ,x))
        (pretty-print `(define y ,y))
        (pretty-print `(define expected ,expected))
        (pretty-print `(define got ',got)))
      'replace)))

(define (call multiply x y)
  (guard (c [#t (list 'raised (condition-message c))]) (multiply x y)))

(define (check case-number x y k cutoff?)
  (let ([expected (schoolbook* x y)])
    (for-each
     (lambda (named)
       (let ([got (call (cdr named) x y)])
         (unless (eqv? got expected)
           (report case-number (car named) x y k expected got))))
     (multipliers k cutoff?))))

;; Checks the product modulo two random 128-bit numbers m: if the product
;; were wrong, the difference would have to be a multiple of both.
(define (check-modulo case-number x y)
  (let ([got (call ssa x y)])
    (for-each
     (lambda (m)
       (unless (and (integer? got)
                    (= (modulo got m) (modulo (* (modulo x m) (modulo y m)) m)))
         (report case-number '$ssa x y #f (list 'modulo m (modulo (* (modulo x m) (modulo y m)) m)) got)))
     (list (+ (random-below (expt 2 128)) 1) (+ (random-below (expt 2 128)) 1)))))

;; ---- coverage ----

(define-values (coverage-counts coverage-names)
  (if (and (not (getenv "SOAK_SSA")) (#%$top-level-bound? '$ssa-coverage))
      ((#%$top-level-value '$ssa-coverage))
      (values #f #f)))

(define (category name) (substring name 0 (let loop ([i 0]) (if (char=? (string-ref name i) #\space) i (loop (+ i 1))))))
(define categories '("line" "branch" "condition" "relational" "loop" "value"))

(define (coverage-summary)
  (apply string-append
         (map (lambda (cat)
                (let loop ([i 0] [hit 0] [all 0])
                  (if (= i (vector-length coverage-names))
                      (format "  ~a ~a/~a" cat hit all)
                      (if (string=? (category (vector-ref coverage-names i)) cat)
                          (loop (+ i 1) (if (> (vector-ref coverage-counts i) 0) (+ hit 1) hit) (+ all 1))
                          (loop (+ i 1) hit all)))))
              categories)))

(define (uncovered)
  (filter (lambda (i) (= (vector-ref coverage-counts i) 0))
          (iota (vector-length coverage-names))))

(define last-uncovered #f)
(define (report-coverage)
  (when coverage-counts
    (printf "coverage:~a\n" (coverage-summary))
    (let ([now (uncovered)])
      (unless (equal? now last-uncovered)
        (set! last-uncovered now)
        (if (null? now)
            (printf "every probe has been reached\n")
            (begin
              (printf "not reached yet:\n")
              (for-each (lambda (i) (printf "  ~a\n" (vector-ref coverage-names i))) now)))))))

;; ---- main loop ----

(printf "ssa-soak: seed ~a~a\n" seed (if coverage-counts "" ", no coverage instrumentation in this build"))
(let loop ([i 0])
  (unless (and (> cases 0) (= i cases))
    (cond
      [(one-in 2000) (let-values ([(x y) (random-large-case)]) (check-modulo i x y))]
      [(one-in 200) (let-values ([(x y) (random-cutoff-case)]) (check i x y #f #t))]
      [else (let-values ([(x y k) (random-case)]) (check i x y k #f))])
    (when (= (mod (+ i 1) 10000) 0)
      (printf "~a cases, ~a mismatches\n" (+ i 1) mismatches)
      (report-coverage))
    (loop (+ i 1))))
(printf "done: seed ~a, ~a cases, ~a mismatches\n" seed cases mismatches)
(report-coverage)
(exit (if (= mismatches 0) 0 1))
