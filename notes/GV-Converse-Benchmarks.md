# Binary GV converse: three-point and sphere-moment benchmarks

Research update, 11 December 2026. The [full English paper](../01-binary-gv/paper/Binary-GV-Research-Note.pdf) extends this note with a degree-two Walsh positivity test. The unrestricted binary Gilbert–Varshamov (GV) converse remains open. This note records a necessary condition for a hypothetical above-GV code, a counterexample to one proposed counting strategy, and the scope of a random-model comparison.

**中文摘要。** 在最小相对距离 \(1/4\) 时，假设码率超过 GV 值，可以强制出现指数多个偏离等边的三元组。但一个真实的低于 GV 的 64 位线性码已有 569,344 个指定类型的三元组；仅靠统一压低总数无法完成逆证。保留距离层的精确球面权重，可以把相对随机基准的指数差写成互信息。任意固定阶的球面矩在指数尺度上仍需配合跨阶一致性等额外约束。

## 1. A necessary three-point condition

Let \(C\subseteq\{0,1\}^n\) have size \(M\), minimum distance at least \(n/4\) and rate \(R=(\log_2 M)/n\). Write \(B_i\) for the average number of neighbors at distance \(i\). Let \(R\ge 1-h_2(1/4)+\eta\) for a fixed \(\eta>0\); all asymptotics below are as \(n\to\infty\). The occupied-layer theorem in [Section 14](../01-binary-gv/paper/Binary-GV-Research-Note.tex) supplies an even \(i\in[n/4,3n/8+O(\sqrt n)]\) with \(B_i\ge 2^{n(\eta+0.0737613-o(1))}\).

For a center \(x\), translate its \(L_x\) neighbors at distance \(i\) to weight-\(i\) binary vectors. On this set the symmetric matrix \(A_{yz}=1-d(y,z)/i\) has rank at most \(n+1\), since \(A=2YY^{\mathsf T}/i-J\), where the rows of \(Y\) are the translated vectors and \(J\) is all ones. Its diagonal is 1 and all entries have absolute value at most 1. If \(|d(y,z)-i|\le0.01n\), the entry has absolute value at most 0.04. The entrywise \(t\)-th power for \(t=\lceil0.0048n\rceil\) has rank at most \(D=\binom{n+t}{t}\), by the rank-one monomial expansion. The trace/Frobenius inequality bounds the number of ordered off-diagonal outliers below by \(L_x^2/D-L_x-L_x^2(0.04)^{2t}\). Here \(D(0.04)^{2t}\le 1/2\) eventually and \(\lim n^{-1}\log_2 D=0.04391473\). On summing over \(x\) and using Jensen's inequality for \(L_x^2\), the number of ordered triples with \(d(x,y)=d(x,z)=i\) and \(|d(y,z)-i|>0.01n\) is at least \(MB_i^2/(4D)\) for large \(n\). Its lower exponent is \(0.2923297+3\eta-o(1)\) (the numerical constant is rounded down).

## 2. Actual codes already have many such triples

The [exact verifier](../sphere_moment_check.py) spans 11 binary generators listed in the script at length 64. All 2,048 words are distinct, and their nonzero weights range from 19 to 48. The weight-24 layer contains 33 words. The layer has 278 **ordered** pairs at distance 30. Translation by each codeword gives exactly **569,344 ordered triples** of type \((24,24,30)\). Here \(11/64<1-h_2(1/4)\).

There is also an asymptotic construction by averaging. Let \(64\mid n\), \(k=\lfloor0.18n\rfloor\), \(i=3n/8\) and \(j=15n/32\). Keep ordered pairs \(u,v\) with coordinate frequencies \((00,10,01,11)=(25,15,15,9)/64\). Their weights are \(i,i\) and \(d(u,v)=j\). The number of such pairs has exponent \(2h_2(3/8)\) by the method of types. A uniform \(k\)-subspace contains their span with probability
\[
\frac{(2^k-1)(2^k-2)}{(2^n-1)(2^n-2)}.
\]
Conditional on containing the span, any other nonzero vector is included with probability \((2^{k-2}-1)/(2^{n-2}-1)\le2^{k-n}\). A union bound against weights below \(n/4\) or above the integer cutoff \(\lfloor 0.85n\rfloor\) costs \(o(1)\), uniformly in the pair, because the bad set has size at most \(2^{(h_2(1/4)+o(1))n}\) and \(0.18+h_2(1/4)<1\). No nonzero span member is bad. Average the rooted count on good subspaces and translate at all \(2^k\) roots. Some such code has at least \(2^{n(0.4488680-o(1))}\) triples of this one type, where the exponent is \(3(0.18)-2+2h_2(3/8)\). The 0.85 distance cutoff is even stricter than the asymptotic Johnson-based cutoff \(1-(1-\sqrt{1-2(1/4)})/2\simeq0.853553\).

So an upper bound on raw counts, uniform over rates and shell indices, cannot contradict the lower exponent from Section 1 arbitrarily close to GV. A bound using the actual rate, shell index and joint distribution can still help.

## 3. Keep the layer-specific entropy

Let \(0<\rho<1/2\), \(r=\lfloor\rho n\rfloor\), and \(V=\binom nr\). If a center is at distance \(r\) from each endpoint of a pair separated by even \(i\), there are \(K_i=\binom{i}{i/2}\binom{n-i}{r-i/2}\) possible centers. Use \(a=i/n\) and \(p=r/n\). The binomial entropy bound gives
\[
n^{-1}\log_2 K_i\le f_p(a)=a+(1-a)h_2\!\left(\frac{p-a/2}{1-a}\right).
\]
The sphere second-moment count, restricted to \(a\le 2p(1-p)+O(n^{-1/2})\), gives a distance layer with \(B_iK_i\ge MV^2/(2^n\operatorname{poly}(n))\) provided \(h_2(\rho)>1-R\). To see the cutoff, in any sphere containing \(L\) codewords the mean distance over ordered pairs including diagonals is at most \(2p(1-p)n\): the coordinate means sum to \(r\), and \(s(1-s)\) is concave. A threshold \(\sqrt n\) above that mean leaves at least a polynomial fraction of \(L^2\) ordered pairs below it. Summing over centers, the diagonal \(MV\) is exponentially smaller than the retained lower bound, by the occupancy assumption.

Thus this layer satisfies
\[
\frac{\log_2 B_i}{n}\ \ge\ R-1+h_2(a)+I_p(a)-O\!\left(\frac{\log n}{n}\right).
\]
The term \(R-1+h_2(a)\) is the rate-matched random-subset exponent. The excess \(I_p(a)=2h_2(p)-h_2(a)-f_p(a)\) is the mutual information of two Bernoulli-\(p\) bits with joint probabilities \((1-p-a/2,a/2,a/2,p-a/2)\). Their total variation from the product law is \(|a-2p(1-p)|\); Pinsker's inequality gives \(I_p(a)\ge 2(a-2p(1-p))^2/\ln 2\). The excess vanishes exactly at the independent type.

## 4. A benchmark for any fixed sphere-moment order

Fix \(t\ge2\). For each ordered tuple of distinct ambient words, start with the uniform \(M\)-subset inclusion weight \((M)_t/(2^n)_t\), with \((z)_t=z(z-1)\cdots(z-t+1)\). Set this weight to zero if any pair in the tuple has a distance outside the permitted interval \([\delta n,u n]\). This is a **formal truncated moment calculation**, not an assertion that these weights come from a probability law on codes.

Relative to the untruncated sphere factorial moment \((V)_t(M)_t/(2^n)_t\), the truncated count has ratio exactly equal to the probability that \(t\) uniform distinct sphere points have all pair distances in the interval. For one pair the distance is twice \(r\) minus twice a hypergeometric overlap, so if \(\delta<2\rho(1-\rho)<u\) with fixed margins, exponential concentration and a union bound give ratio \(1-O_t(e^{-cn})\) for some \(c>0\). Conditioning on distinct points changes the estimate by an exponentially small amount. The exponent remains \(t[R+h_2(\rho)-1]\). When the occupancy mean \(\mu=MV/2^n\) grows exponentially this is also the exponent of the elementary lower bound from the convexity of the piecewise-linear interpolation of \(L\mapsto (L)_t\) on the nonnegative integers: averaging yields at least \((\lfloor\mu\rfloor)_t\).

This comparison is uniform for radii in compact subsets with positive distance margins. For example, with \(\delta=1/4\) and \(u=0.85\), if \(1-h_2(1/4)<R<1-h_2((1-\sqrt{1/2})/2)\simeq0.399124\), every fixed \(\rho\le1/4\) satisfying \(h_2(\rho)>1-R\) has its typical distance inside the permitted interval. The comparison applies only to leading exponents of these separate moment tests. It does not give feasibility for exact cross-order marginal identities, semidefinite constraints, or orders growing with \(n\).

## Reproduce the finite computations

From the repository root, run `make sphere-moments`. The script checks the length-64 fixture and a separate exact identity relating the overlap coefficients to the hypergeometric distance law on a finite sphere. The asymptotic arguments above are analytic and are not part of the Lean companion.
