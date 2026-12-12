/- G852e (cycle 1748): the infinite diagonal extraction for the continuous-time limit of the Galerkin scheme.
   Proved (no axioms): uniform bound (ns/GlobalEZAll), uniform Hölder-1/2 modulus of the interpolants
   (ns/InterpModes.holder_interp), and the finite extraction (ns/NestExtract.extract: among m·N^d + 1 truncations,
   m + 1 share the box at every level ℓ < d; ns/BoxClose, ns/CloseInterp turn shared boxes into closeness).
   Open: an infinite subsequence of truncations M_1 < M_2 < … sharing boxes at every level. Choosing at each level a
   box with infinitely many members is not constructive (Classical.choice is excluded). Paths:
   (1) a computable box selection from an a-priori convergence rate (e.g. a Cauchy estimate between truncations
       M and M' — StepCauchy-type bounds in M, which exist only for small data);
   (2) state the limit as a statement about the finite extraction with explicit sizes (a "metastable" or
       Kreisel-style finitary convergence: for every ε and every rate F there is a window where the truncations are
       ε-close), provable from NestExtract alone;
   (3) small data: GlobalEZ data with the StepCauchy estimate give genuine convergence with a rate — no extraction.
   Path (2) is the next concrete goal (G852e: metastable convergence of the interpolants). -/

/- G852g (cycle 1762): path (3) of G852e without extraction. For small energy × enstrophy data the truncation error
   per step is bounded (ns/TruncBound.err_bound: ≲ ι²A Z (C₂ + C₁/(R+1)²)) and the step-size error is O(k)
   (ns/StepCauchy). Missing piece: a truncation-Cauchy recursion — run the R-scheme and the R'-scheme (R < R') from
   the same data, feed err_bound into EnstLipschitz/ErrRec as the local defect, and get
   Qe(a^R_n, P_R a^{R'}_n) ≤ gⁿ·n·(defect(R)), defect(R) → 0 as R → ∞ uniformly on GlobalEZ data. With StepCauchy this
   makes the interpolants Cauchy in (R, k) with explicit rates, so the limit exists constructively (no choice). -/

/- G795-P (2026-12-06): closeness on [0, T*] (the blocker of G795), split into lemmas for the CN scheme on integer
   modes. Notation: run a, Z_t = Z(a_t), s_t = a_t + a_{t+1}, D_t = Z(s_t), E_0 = E(a_0), λ a level.
   Tools present: energy equality/inequality (CN3DEnergy, CN3DGlobal, CN3DDissip), discrete Serrin continuation
   (SerrinAgmon, SerrinWindows), conditional window convergence (WindowCondMemP, GlobalCondQP: Q bounded at window
   starts ⇒ convergence), small data after a small step (CNSmallBranch, CNEventual, CNEndpoint).
   Tools absent in every repository (THEOREM_INDEX.tsv, lib_shared, totality3 ym): local energy inequality with a
   space cutoff (Caffarelli–Kohn–Nirenberg type), ε-regularity on parabolic cylinders, L³ / backward-uniqueness
   (Escauriaza–Seregin–Šverák) criterion.
   P1 (reduction, proved pieces): closeness at T* ⇐ Q(t) ≤ Qmax for t ≤ T* uniformly in h and truncation
       (WindowCondMemP.large_cond_mem_P + GlobalCondQP).
   P2 (reduction, proved): Z bounded on [0, N] ⇐ Serrin budget N·Σ_{k<N} P_k ≤ q²/(A²CM) (SerrinAgmon.continuation).
   P3 (provable, next): bad-step count. With a marking s (s t = true ⇒ λ ≤ D_t):
       hνλ · #{t < N : s t = true} ≤ E_0     (CN3DDissip + indicator sum).
   P4 (provable at fixed truncation): one bad step multiplies Z by at most g = (Cfin/4)·(λ'/λ) (CNEndpoint, with
       D_t ≤ λ' an a-priori midpoint bound), so Z_N ≤ g^{#bad} · Zb with #bad ≤ E_0/(hνλ) (P3).
   P5 (open, the regularity problem): a truncation-uniform g in P4, or a truncation-uniform λ' — equivalent to a
       uniform enstrophy bound through the bad steps.
   P6 (open): CKN-type ε-regularity would bound the set of bad (t, x); in the Fourier–Galerkin frame there is no
       space cutoff, so the CN tool is the shell version (ShellCouple locality, NS_MAP "RG route"). -/
