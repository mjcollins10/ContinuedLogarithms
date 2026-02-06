{-
 - implementation of continued logarithms
 - no attempt (yet) at robustness; computations can go on forever
 - (i.e. (sqrt 2)^2 et c.)
 -}

import Data.Ratio -- get (%) operator for rational arithmetic
import System.IO

infinity :: Integer
infinity = 999999999999
ratInfinity = infinity%1
epsDefault = 1%(2^32) -- default threshold for 'equality'
pmInf = (-infinity%1, infinity%1) 

-- definition of continued logarithm ('-1' can appear only at beginning)
-- with 'impatient' handling of x < 1
-- undefined for x <= 0
ratToClog_ 1 = []
ratToClog_ x | x < 1 = (-1):(ratToClog_ (1/x))
             | x < 2 = (0):(ratToClog_ (1/(x-1)))
             | otherwise = (1):(ratToClog_ (x/2))

-- write sequence of k halvings as [k]
-- 'show' will use this representation;
-- arithmetic algorithms work on binary representation
compress [] = []
compress [n] = [n] 
compress ((-1):cl) = (-1):(compress cl)
compress (0:cl) = 0:(compress cl)
compress (k:0:cl) = k:(compress cl)
compress (k:cl) = compress $ (k+1):(tail cl)

ratToClog x = MakeClog_ (ratToClog_ x)

uncompress [] = []
uncompress [n] = [ 1 | k <- [1..n] ]
uncompress (0:cl) = 0:(uncompress cl)
uncompress ((-1):cl) = (-1):(uncompress cl)
uncompress (k:cl) = (uncompress [k]) ++ (0:(uncompress cl))

-- TODO: clogToRat
clogToFloat_ [] = 1
clogToFloat_ [k] = 2^k
clogToFloat_ ((-1):cl) = 1/(clogToFloat_ cl)
clogToFloat_ (0:cl) = (1 + 1/(clogToFloat_ cl))
clogToFloat_ (1:cl) = 2*(clogToFloat_ cl)
clogToFloat n x = clogToFloat_ (take n (getClog_ x))

-- must be able to estimate accuracy of truncated cLog;
-- do we measure as absolute distance or ratio?

newtype Clog = MakeClog_ { getClog_ :: [Integer] }
-- create CL from compressed representation
makeClog terms = MakeClog_ (uncompress terms)

-- crude for now; eventually display to within default accuracy
instance Show Clog where
  show x = "clog" ++ (show (take 32 (compress (getClog_ x))))

-- range_ is min,max of *integer part* of bihomomorphic matrix (axy + bx +cy + d)/(exy + fx + gy + h)
-- as x,y vary independently from *zero* to infinity
-- with no sign change in denominator this is min,max of {a/e, b/f, c/g, d/h}
-- ratRange_ is min,max of bihomomorphic matrix
openceil n d   = (div n d) + if (mod n d) == 0 then -1 else 0 -- if asymptotic upper bound is k, integer part is <= k-1
getmin adj n d = if d /= 0 then (div n d)      else adj*(signum n)*infinity 
getmax adj n d = if d /= 0 then (openceil n d) else adj*(signum n)*infinity 
getrat adj n d = if d /= 0 then (n%d) else (adj*(signum n)*infinity)%1 
range_ [numr,denr] | any (>0) denr && any (<0) denr && any (/= 0) numr = (-infinity,infinity) -- sign change in denominator
                   | otherwise = ( fromIntegral (minimum [ getmin adj n d | (n,d) <- zip numr denr , (n,d) /= (0,0) ]),
                                   fromIntegral (maximum [ getmax adj n d | (n,d) <- zip numr denr , (n,d) /= (0,0) ]) )
                                      where adj = if all (<= 0) denr && any (<0) denr then (-1) else 1 -- negative as denominator approaches zero

-- TODO: ratRange should return (1,1) when num == den, even if den could be zero!
ratRange_ [numr,denr] | any (>0) denr && any (<0) denr && any (/= 0) numr = pmInf -- sign change in denominator
                      | otherwise = ( minimum ratios, maximum ratios )
                                      where adj = if all (<= 0) denr && any (<0) denr then (-1) else 1 -- negative as denominator approaches zero
                                            ratios = [ getrat adj n d | (n,d) <- zip numr denr , (n,d) /= (0,0) ]

-- aside from initial (-1), can assume we only have to represent quantities > 1
-- to compute range of a bihomomorphic matrix as x,y vary from 1 to infinity
-- it is convenient to shift xx,yy = x-1,y-1 and find range assuming xx,yy > 0
shift [a,b,c,d] = [a, a+b, a+c, a+b+c+d]
shift [p,q] = [p, p+q]

-- find min,max value of matrix assuming x,y >= 1
range matrix = range_ (map shift matrix)
ratRange matrix = ratRange_ (map shift matrix)

-- rewrite x as 1/x, 2x, or 1 + 1/x
-- use ingestX for one-variable homographic matrix
ingestX (term:rest) [[a,b,c,d],[e,f,g,h]] 
                 | term == (-1) = [[c,d,a,b],[g,h,e,f]]
                 | term == 0    = [[a+c, b+d, a, b], [e+g, f+h, e, f]]
                 | term == 1    = [[2*a, 2*b, c, d],[2*e, 2*f, g, h]]
                 | otherwise = [[0,0,0,0],[0,0,0,0]] -- error, should never happen
ingestX (term:rest) [[p,q],[r,s]]
                 | term == (-1) = [[q,p],[s,r]]
                 | term == 0    = [[p+q,p],[r+s,r]]
                 | term == 1    = [[2*p,q],[2*r,s]]
                 | otherwise = [[0,0],[0,0]] -- error, should never happen
-- set x <- 1                  
ingestX [] [[a,b,c,d],[e,f,g,h]] = [[0,0,a+c,b+d],[0,0,e+g,f+h]]
ingestX [] [[p,q],[r,s]] = [[0,p+q],[0,r+s]]

ingestY (term:rest) [[a,b,c,d],[e,f,g,h]] 
                 | term == (-1) = [[b,a,d,c],[f,e,h,g]]
                 | term == 0    = [[a+b, a, c+d, c],[e+f, e, g+h, g]]
                 | term == 1    = [[2*a, b, 2*c, d],[2*e, f, 2*g, h]]
                 | otherwise = [[0,0,0,0],[0,0,0,0]]
-- set y <- 1
ingestY [] [[a,b,c,d],[e,f,g,h]] = [[0,a+b,0,c+d],[0,e+f,0,g+h]]


-- mat representing rest of clog.
-- TODO: remove common factors
-- TODO: use -2 to represent negatives
produce (-1) [num,den] = [den,num]
produce 1    [num,den] = [num, [2*d | d <- den]]
produce 0    [num,den] = [den, [n-d | (n,d) <- zip num den]]

-- one iteration of Gosper's algorithm:
-- produce the next term of output if we can; otherwise read both x and y 
-- as with CFs, reading both variables in lockstep is not strictly necessary
-- current state is ( (unread part of x, unread part of y), current bihomomorphic matrix )
-- NOTE: termination of input sets x <- 1 or y <- 1 (check)
tail_ z = if z == [] then [] else tail z
step curM x y  | lo >= 2             = 1:(step (produce 1 curM) x y)
               | lo > 1 && hi < 2   = 0:(step (produce 0 curM) x y)
               | hi < 1              = (-1):(step (produce (-1) curM) x y)
               | lo == 1 && hi == 1 = []
               | otherwise           = step (ingestY y (ingestX x curM)) (tail_ x) (tail_ y)
                        where (lo,hi) = ratRange curM

-- matrix initializations for arithmetic
-- (step uses ratRange, which assumes x,y >= 1; so ingest first)
addClog_ x y = step  (ingestY y (ingestX x [[0,1,1,0],[0,0,0,1]])) (tail_ x) (tail_ y)
subClog_ x y = step  (ingestY y (ingestX x [[0,1,-1,0],[0,0,0,1]])) (tail_ x) (tail_ y)
mulClog_ x y = step  (ingestY y (ingestX x [[1,0,0,0],[0,0,0,1]])) (tail_ x) (tail_ y)
divClog_ x y = step  (ingestY y (ingestX x [[0,1,0,0],[0,0,1,0]])) (tail_ x) (tail_ y)
arithClog_ m x y = step  (ingestY y (ingestX x m)) (tail_ x) (tail_ y) 


---------------------------      transcendental functions
longestCommonPrefix [] x = []
longestCommonPrefix x [] = []
longestCommonPrefix (x:t0) (y:t1) | x==y = x:(longestCommonPrefix t0 t1)
                                  | otherwise = []

prodList [] m = m
prodList (t:ts) m = prodList ts (produce t m)


-- arcsin(x)/x
-- get common prefix of lower/upper bound
-- always m <= n
-- M_m (M_{m+1} ( .... M_n(w,1) ...) ) and M_m (M_{m+1} ( .... M_n(w,1/(1-w)) ...) )  
asinMat n = [[(2*n-1)^2,0,0,2*n*(2*n+1)],[0,0,0,2*n*(2*n+1)]]
lowerBoundAux matrix prefix w m n = if m == n then arithClog_ initMat (getClog_ w) (getClog_ (ratToClog (1%1)))
                                       else arithClog_ initMat (getClog_ w) (lowerBoundAux matrix [] w (m+1) n)
                                       where initMat = prodList prefix (matrix m)

upperBoundAux matrix prefix w m n = if m == n then arithClog_ initMat (getClog_ w) (getClog_ (1/(1-w)))
                                       else arithClog_ initMat (getClog_ w) (upperBoundAux matrix [] w (m+1) n)
                                       where initMat = prodList prefix (matrix m)
-- matrix <- asinMat
lowerBoundAsin prefix w n = lowerBoundAux asinMat prefix w 1 n
upperBoundAsin prefix w n = upperBoundAux asinMat prefix w 1 n
clAsin x = x * (MakeClog_ $ asinBounds w [] 3)
            where w = x*x
asinBounds w lastPrefix n = nextPrefix ++ (asinBounds w (lastPrefix++nextPrefix)  (n+1)) 
                        where nextPrefix = longestCommonPrefix  (lowerBoundAsin lastPrefix w n)
                                                                (upperBoundAsin lastPrefix w n)

-- to generate pi:
clPi = ( 6 * (clAsin (ratToClog (1%2))) )
allTerms x = compress $ getClog_ x
f x =  MakeClog_ $ asinBounds (x*x) [] 5
-- could use upper/lower bounding for exp(x) as well; how does it compare computationally?

-- e^x
expMat n = [[1,0,0,n],[0,0,0,n]] -- 1 + xy/n
clExp x | x > 1 = (clExp (x/2))*(clExp (x/2))
        | otherwise  = clExp_ (getClog_ x)
clExp_ x = MakeClog_ (clExpIter_ 1 x)
clExpIter_ n x = prefix ++ ( arithClog_ (prodList prefix (expMat n)) x (clExpIter_ (n+1) x) )
                  where prefix = makePrefix n
clE = clExp 1
clSqrtE = clExp $ ratToClog (1%2)
-- we know the first few terms of y_n(x)
makePrefix n = if n==1   then [] else [0] ++ floorLog (n%2)
floorLog k   = if k >= 2 then [1]++(floorLog (k/2)) else []

-- possibly optimized implementation of exp(x)
-- usually faster; exp(pi/7) is especially difficult for some reason?
-- indistinguishable (and much faster) on rational x
-- clCos also much faster on rational x
clHalf = ratToClog (1%2)
clExpOPT x | x > 1      = (clExpOPT (x/2))*(clExpOPT (x/2))
           | x > clHalf = (clExpOPT (x - clHalf)) * clSqrtE
           | otherwise  = clExpOPT_ (getClog_ x)
clExpOPT_ x = MakeClog_ (clExpIterOPT_ 1 x)
-- valid only for 0 < x < 1/2:
clExpIterOPT_ n x = prefix ++ ( arithClog_ (prodList prefix (expMat n)) x (clExpIterOPT_ (n+1) x) )
                  where prefix = [0] ++ floorLog (n%1)


-- u/l implementation of exp
-- maybe a bit slower than iterative/recursive implementation
-- yet better for exp(log(x))??
lowerBoundExp prefix w n = lowerBoundAux expMat prefix w 1 n
upperBoundExp prefix w n = upperBoundAux expMat prefix w 1 n
clExpULB x | x > 1     = (clExpULB (x/2))*(clExpULB (x/2))
           | otherwise = (MakeClog_ $ expBounds x [] 3)
expBounds w lastPrefix n = nextPrefix ++ (expBounds w (lastPrefix++nextPrefix)  (n+1)) 
                        where nextPrefix = longestCommonPrefix  (lowerBoundExp lastPrefix w n)
                                                                (upperBoundExp lastPrefix w n)


-- cos x (if |x| < pi/2)
cosMat n = [[-1,0,0,2*n*(2*n-1)],[0,0,0,2*n*(2*n-1)]]
clCos x = MakeClog_ ( clCosIter_ 1 (getClog_ (x*x)) )
clCosIter_ n w = prefix ++ ( arithClog_ (prodList prefix (cosMat n)) w (clCosIter_ (n+1) w) )
                  where prefix = if n==1 then [-1] else [-1,0] ++ (floorLog ((8*n*n - 4*n - 5)%5))

-- log x 
-- g(w) = 1 + w/3 + w^2/5 + w^3/7 + ...
-- valid for 1 \leq x \ 2
-- very slow convergence; artihClog should be able to read more terms from w if other input is blocked!
-- try same upper/lower bound method that worked for arcsin
-- note that we can write u/l bound algorithm "generically" with asinMat as a *parameter*
-- look at $g_1(w)$ separately
logMat n = [[2*n-1,0,0,2*n+1],[0,0,0,2*n+1]] -- 1 + (2*n-1)/(2*n+1) xy
{-- g_ w = gIter_ 1 w
gIter_ n w = prefix ++ ( arithClog_ (prodList prefix (logMat n)) w (gIter_ (n+1) w) )
                  where prefix = [0] ++ (floorLog ((16*n + 8)%(2*n-1)))
clLog x = 2 * z * (MakeClog_ (g_ w))
          where z = (x - 1)/(x + 1)
                w = getClog_ (z * z)
 --}
-- u/l bound method
-- some slight error here;
-- fractional part of g(w) is half what it should be
lowerBoundLog prefix w n = lowerBoundAux logMat prefix w 1 n
upperBoundLog prefix w n = upperBoundAux logMat prefix w 1 n

clLog  x | x < 1 = clLog (1/x) -- ignore negatives for now
         | x > 2 = (clLog (x/2)) + (clLog $ ratToClog (2%1))
         | otherwise = 2 * z * (MakeClog_ $ logBounds w [] 3)
                   where z = (x - 1)/(x + 1)
                         w = z * z
logBounds w lastPrefix n = nextPrefix ++ (logBounds w (lastPrefix++nextPrefix)  (n+1)) 
                        where nextPrefix = longestCommonPrefix  (lowerBoundLog lastPrefix w n)
                                                                (upperBoundLog lastPrefix w n)

instance Num Clog where
  fromInteger n  = ratToClog (n%1)
  x + y = MakeClog_ (addClog_ (getClog_ x) (getClog_ y))
  x - y = MakeClog_ (subClog_ (getClog_ x) (getClog_ y))
  x * y = MakeClog_ (mulClog_ (getClog_ x) (getClog_ y))
  -- for now, do not implement negative numbers
  abs x = x
  signum x = 1

instance Fractional Clog where
  x / y          = MakeClog_ (divClog_ (getClog_ x) (getClog_ y))
  fromRational x = ratToClog x

-- for now, do not worry about (sqrt 2)^2 problem; might loop forever
instance Eq Clog where
  x == y = (take 32 (getClog_ x)) == (take 32 (getClog_ y))
instance Ord Clog where
  x <= y = (head (getClog_ (y/x))) >= 0


