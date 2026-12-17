# The Anticommuting Candidate for Unclonable Encryption Is Insecure

Verification files for the paper by Pierre Botteron ([arXiv:2612.27196](https://arxiv.org/abs/2612.27196)).

For any number K of pairwise anticommuting observables, a fixed splitting channel wins with probability 17/32 on every key and each plaintext. The split is chosen before the key is revealed. The small calculation and the proof of the lift are independent of the computer-assisted results for the first failure of Conjecture 1.

## Start with the constant attack

With Python 3.10 or later, from the repository root, run

    python3 -I -S verify_counterexample.py

This uses only the standard library. The expected moments are 3/16, 3/16 and 3/4. The Python script checks the exact matrices and also tests the sign formulas on short words. The Lean proof treats arbitrary K.

## Lean 4

The files in lean/ use Lean and Mathlib v4.24.0. With elan and Git installed, run

    cd lean
    lake update
    lake exe cache get
    lake build
    lake env lean Main.lean

The last command prints the axioms of Attack.Circuit.seventeen_over_thirty_two. The expected list is propext, Classical.choice and Quot.sound. All finite reductions use the Lean kernel. There are no proof placeholders or custom axioms.

* Local.lean checks both scaled unitary blocks, the 16-term input expansion and the three contractions using four integer coordinates for 1, sqrt(6), i and i sqrt(6).
* Attack.lean gives an abstract operator proof of compression, assuming the commutation rules of the registers. Its separate constant_win lemma assumes product-state factorization. It can be read independently of the direct calculation in Circuit.lean.
* Circuit.lean gives the direct expansion in Appendix A. A selected prefix and suffix contain only gates whose label bit is one. The bra label differs from the ket label exactly when Charlie acts. The function raw computes all non-matrix phases, and contract sums over input and output flags. The auxiliary theorem evaluates the three resulting sums by kernel reduction. The ciphertext lemma works in a ring with adjoint.
* Main.lean specializes this calculation to every label of every finite anticommuting family. In the main theorem, E is the real part of the input expectation. Only E(1) = 1, E(-x) = -E(x), E(G_i) = s and s² = 1 are required in addition to the reflection and anticommutation identities. No auxiliary moments or probability bounds are assumed.

The theorem is about the expanded Born score defined by winning. The derivation of this expression from the tensor-product circuit, the interpretation of a split as a channel and the security definitions are in the paper. These parts are outside the Lean development. The other results of the paper use the following independent checkers.

## All arithmetic checks

From the repository root, run

    python3 check.py --standard-only

This checks the constant calculation, asymptotic upper certificate, finite sum-of-squares identities and degree lower bounds. To include the finite collective attack, install NumPy and run

    python3 -m pip install numpy
    python3 check.py

For the collective calculation use a 64-bit Linux system with a C++17 compiler supporting __int128 (GCC or Clang). The script uses c++ by default, or the compiler named by CXX. It builds kernel.cpp in a temporary directory. Enable Python assertions. No SDP solver is needed. Allow several minutes for all checks. The Lean proof is built separately.

| File | Result checked |
| --- | --- |
| verify_limit.py | Upper endpoint 0.543793873305412581913202249575 and a finite correction below 121/(K−8) |
| verify.py | Exact SOS certificates covering K = 8 through 76, using the transfer in Section 4.1 |
| degrees.py | Degree two is insufficient for K = 17 to 40 and degree three for K = 41 to 70 |
| separate.py | Degree four is insufficient for K = 71 to 76 |
| collective/verify_collective.py | A strictly positive gap for each K = 205 through 256, with rigorous error bounds |

The elementary SOS for K at most 7 and the linear degree obstruction are proved in the paper. The constant attack beats the conjectured value from 257 onwards. Thus 77 ≤ K* ≤ 205. A separating functional is an obstruction to a restricted SOS proof and need not be a quantum strategy. The exact K* and the exact limiting value remain open.

## Data conventions

Run an individual SOS check by giving the certificate indices, for example

    python3 -I -S verify.py 51 75 76

The certificate at 51 covers 45 to 51. The code checks that the union of the intervals covers every integer in the stated range. A positive letter represents b and a negative one represents c. The magnitude is the label. Degree counts letters before squaring.

Each certs/N.json stores [N,D,t,blocks] with beta = t/D. A block stores [m,columns,triangle,h]. Each triple [w,x,y] contributes (x + y sqrt(N)) times the alternating polynomial D_m(w) of Appendix B. For a lower-triangular entry, an integer represents itself and [a,b] represents a + b sqrt(N). Divide by D h on the diagonal and by 2 D h off it. The factor 2^(-m) in the paper is separate. The verifier expands signed word orbits and checks positivity with integer lower bounds on Schur complements.

The files degrees/mK.json and the six functional files named in separate.py give exact values on word orbits, divided by the empty-word value. Some files also contain higher moments left over from the search. Only the degree specified in the checker is used. The file level4.json holds the five lists of words and integer factors of the limiting certificate.

In collective/inputs.npz the final coordinate holds real and imaginary integer parts in units of 2^(-48). The order is (bit, d-index, r-index) on both registers with d = 8 and r = 5. The arrays p,q,U,V,R,H,L specify the data in Appendix C before normalization, polar correction, projection and centering. H is stored by control bit. All decisions use integers or fractions. Decimal values in the log are for display. The input bound 2^53 on each coordinate and at most 2^19 complex products per entry give a signed accumulator of magnitude at most 2^126 before rounding. The kernel checks the output range before conversion to int64.

The certificates and strategy data suffice to verify the results without repeating the numerical search.

## Citation

If you use these verification files, please cite the paper.

```bibtex
@misc{botteron2026anticommuting,
  author        = {Botteron, Pierre},
  title         = {{The Anticommuting Candidate for Unclonable Encryption Is Insecure}},
  year          = {2026},
  eprint        = {2612.27196},
  archivePrefix = {arXiv},
  primaryClass  = {quant-ph},
  url           = {https://arxiv.org/abs/2612.27196}
}
```
