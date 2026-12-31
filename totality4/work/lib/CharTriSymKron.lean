/-
  lib/CharTriSymKron.lean — T46 shared library, cycle 757 (G665, G666): coefficients of Sym^aT ⊗ Sym^bU for (triangularizable) upper triangular 2×2.

    c_kron_tri_lt   X, Y upper triangular within size ⇒ c_k(fl(X⊗Y)) = e_k(X_ii·Y_jj)   (diagonal values via d, e)
    c_tri_a_b       T₁₀ = U₁₀ = 0 ⇒ c_k(Sym^aT ⊗ Sym^bU) = e_k(g_a(T)_i·g_b(U)_j)
    c_trz_a_b       triangularization (PAQ, P'BQ') ⇒ c_k(Sym^aA ⊗ Sym^bB) = e_k(g_a(PAQ)_i·g_b(P'BQ')_j)   (a, b ≤ 3, any k)
  Lean 4 core only, no axioms.
-/
import lib.CharTriSym

namespace LibCharTriSymKron
open DetChain LibRing LibSum LibDet LibMat LibKron LibKronDetGen LibDivModOwn LibSym2 LibSym3 LibCharTriPow

variable {R : Type} (K : CRing R)

theorem t1_tri (T : Nat → Nat → R) (h10 : T 1 0 = K.zero) : ∀ i j, j < i → i < 2 → T i j = K.zero
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 1, 0, _, _ => h10
  | 1, _ + 1, h, _ => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | _ + 2, _, _, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero _)

/-- **Coefficients of the Kronecker product of two upper triangular matrices (within size).** -/
theorem c_kron_tri_lt (n' m' k : Nat) (X Y : Nat → Nat → R) (d e : Nat → R)
    (hX : ∀ i j, j < i → i < n' + 1 → X i j = K.zero) (hY : ∀ i j, j < i → i < m' + 1 → Y i j = K.zero)
    (hd : ∀ s, s < n' + 1 → X s s = d s) (he : ∀ s, s < m' + 1 → Y s s = e s) :
    LibCharPolyC.c K k ((m' + 1) * (n' + 1)) (fl (m' + 1) (kron K X Y))
      = LibTriCoefAll.esym K ((m' + 1) * (n' + 1)) k (LibRSDiag.γ K (m' + 1) d e) := by
  let mk : (Nat → Nat → R) → Nat → Nat → R := fun Z s t => cond (Nat.blt t s) K.zero (Z s t)
  have mk_eq : ∀ (N : Nat) (Z : Nat → Nat → R), (∀ i j, j < i → i < N → Z i j = K.zero) → ∀ s t, s < N → Z s t = mk Z s t := by
    intro N Z hZ s t hs
    cases Nat.decLt t s with
    | isTrue h => rw [hZ s t h hs]; show K.zero = cond (Nat.blt t s) _ _; rw [blt_true t s h]; rfl
    | isFalse h => show _ = cond (Nat.blt t s) _ _; rw [blt_false t s h]; rfl
  have mk_low : ∀ (Z : Nat → Nat → R) (s t : Nat), t < s → mk Z s t = K.zero := fun Z s t h => by
    show cond (Nat.blt t s) _ _ = _; rw [blt_true t s h]; rfl
  have mk_diag : ∀ (Z : Nat → Nat → R) (s : Nat), mk Z s s = Z s s := fun Z s => by
    show cond (Nat.blt s s) _ _ = _; rw [blt_false s s (Nat.lt_irrefl s)]; rfl
  have hc := LibKronCoef.c_kron_tri K k (n' + 1) m' (mk X) (mk Y) (mk_low X) (mk_low Y)
  rw [Nat.mul_comm (n' + 1) (m' + 1)] at hc
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl (m' + 1) (kron K (mk X) (mk Y))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
    show K.mul (X (dm (m' + 1) p).1 (dm (m' + 1) q).1) (Y (dm (m' + 1) p).2 (dm (m' + 1) q).2)
      = K.mul (mk X (dm (m' + 1) p).1 (dm (m' + 1) q).1) (mk Y (dm (m' + 1) p).2 (dm (m' + 1) q).2)
    rw [mk_eq _ X hX _ _ hp1, mk_eq _ Y hY _ _ hp2])) (hc.trans ?_)
  apply esym_ext_lt; intro p hp
  have ⟨hp1, hp2⟩ := LibKronSim.rng2 n' m' p hp
  show K.mul (mk X _ _) (mk Y _ _) = K.mul (d _) (e _)
  rw [mk_diag, mk_diag, hd _ hp1, he _ hp2]

theorem c_tri_1_2 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (3 * 2) (fl 3 (kron K T (s2 K U)))
      = LibTriCoefAll.esym K (3 * 2) k (LibRSDiag.γ K 3 (fun i => T i i) (LibCharSymDiag.g2 K (fun i => U i i))) :=
  c_kron_tri_lt K 1 2 k _ _ _ _ (t1_tri K T hT) (LibSym2Tri.s2_tri K U hU) (fun _ _ => rfl) (LibCharTriSym.s2_diag_tri K U hU)

theorem c_trz_1_2 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (3 * 2) (fl 3 (kron K A (s2 K B)))
      = LibTriCoefAll.esym K (3 * 2) k (LibRSDiag.γ K 3 (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i) (LibCharSymDiag.g2 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i))) := by
  refine (LibCharKron.c_kron_sim K 1 2 k A P Q (s2 K B) (s2 K P') (s2 K Q') hPQ (LibCharS22Diag.s2_pq K P' Q' hPQ')).symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 3 (kron K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q')))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 1 2 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 1 2 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j _ _ => rfl) (dm 3 p).1 (dm 3 q).1 hp1 hq1)) ((fun i j hi hj => LibCharS22Diag.s2_conj3 K P' B Q' i j hi hj) (dm 3 p).2 (dm 3 q).2 hp2 hq2))) ?_
  exact c_tri_1_2 K k _ _ hT hU

theorem c_tri_1_3 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (4 * 2) (fl 4 (kron K T (s3 K U)))
      = LibTriCoefAll.esym K (4 * 2) k (LibRSDiag.γ K 4 (fun i => T i i) (LibCharSymDiag.g3 K (fun i => U i i))) :=
  c_kron_tri_lt K 1 3 k _ _ _ _ (t1_tri K T hT) (LibSym3Tri.s3_tri K U hU) (fun _ _ => rfl) (LibCharTriSym.s3_diag_tri K U hU)

theorem c_trz_1_3 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (4 * 2) (fl 4 (kron K A (s3 K B)))
      = LibTriCoefAll.esym K (4 * 2) k (LibRSDiag.γ K 4 (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i) (LibCharSymDiag.g3 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i))) := by
  refine (LibCharKron.c_kron_sim K 1 3 k A P Q (s3 K B) (s3 K P') (s3 K Q') hPQ (LibCharSymKron.s3_pq K P' Q' hPQ')).symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 4 (kron K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q')))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 1 3 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 1 3 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j _ _ => rfl) (dm 4 p).1 (dm 4 q).1 hp1 hq1)) ((fun i j hi hj => LibCharSymKron.s3_conj4 K P' B Q' i j hi hj) (dm 4 p).2 (dm 4 q).2 hp2 hq2))) ?_
  exact c_tri_1_3 K k _ _ hT hU

theorem c_tri_2_1 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (2 * 3) (fl 2 (kron K (s2 K T) U))
      = LibTriCoefAll.esym K (2 * 3) k (LibRSDiag.γ K 2 (LibCharSymDiag.g2 K (fun i => T i i)) (fun i => U i i)) :=
  c_kron_tri_lt K 2 1 k _ _ _ _ (LibSym2Tri.s2_tri K T hT) (t1_tri K U hU) (LibCharTriSym.s2_diag_tri K T hT) (fun _ _ => rfl)

theorem c_trz_2_1 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (2 * 3) (fl 2 (kron K (s2 K A) B))
      = LibTriCoefAll.esym K (2 * 3) k (LibRSDiag.γ K 2 (LibCharSymDiag.g2 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i)) (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i)) := by
  refine (LibCharKron.c_kron_sim K 2 1 k (s2 K A) (s2 K P) (s2 K Q) B P' Q' (LibCharS22Diag.s2_pq K P Q hPQ) hPQ').symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 2 (kron K (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q'))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 2 1 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 2 1 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j hi hj => LibCharS22Diag.s2_conj3 K P A Q i j hi hj) (dm 2 p).1 (dm 2 q).1 hp1 hq1)) ((fun i j _ _ => rfl) (dm 2 p).2 (dm 2 q).2 hp2 hq2))) ?_
  exact c_tri_2_1 K k _ _ hT hU

theorem c_tri_2_2 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (3 * 3) (fl 3 (kron K (s2 K T) (s2 K U)))
      = LibTriCoefAll.esym K (3 * 3) k (LibRSDiag.γ K 3 (LibCharSymDiag.g2 K (fun i => T i i)) (LibCharSymDiag.g2 K (fun i => U i i))) :=
  c_kron_tri_lt K 2 2 k _ _ _ _ (LibSym2Tri.s2_tri K T hT) (LibSym2Tri.s2_tri K U hU) (LibCharTriSym.s2_diag_tri K T hT) (LibCharTriSym.s2_diag_tri K U hU)

theorem c_trz_2_2 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (3 * 3) (fl 3 (kron K (s2 K A) (s2 K B)))
      = LibTriCoefAll.esym K (3 * 3) k (LibRSDiag.γ K 3 (LibCharSymDiag.g2 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i)) (LibCharSymDiag.g2 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i))) := by
  refine (LibCharKron.c_kron_sim K 2 2 k (s2 K A) (s2 K P) (s2 K Q) (s2 K B) (s2 K P') (s2 K Q') (LibCharS22Diag.s2_pq K P Q hPQ) (LibCharS22Diag.s2_pq K P' Q' hPQ')).symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 3 (kron K (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q')))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 2 2 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 2 2 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j hi hj => LibCharS22Diag.s2_conj3 K P A Q i j hi hj) (dm 3 p).1 (dm 3 q).1 hp1 hq1)) ((fun i j hi hj => LibCharS22Diag.s2_conj3 K P' B Q' i j hi hj) (dm 3 p).2 (dm 3 q).2 hp2 hq2))) ?_
  exact c_tri_2_2 K k _ _ hT hU

theorem c_tri_2_3 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (4 * 3) (fl 4 (kron K (s2 K T) (s3 K U)))
      = LibTriCoefAll.esym K (4 * 3) k (LibRSDiag.γ K 4 (LibCharSymDiag.g2 K (fun i => T i i)) (LibCharSymDiag.g3 K (fun i => U i i))) :=
  c_kron_tri_lt K 2 3 k _ _ _ _ (LibSym2Tri.s2_tri K T hT) (LibSym3Tri.s3_tri K U hU) (LibCharTriSym.s2_diag_tri K T hT) (LibCharTriSym.s3_diag_tri K U hU)

theorem c_trz_2_3 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (4 * 3) (fl 4 (kron K (s2 K A) (s3 K B)))
      = LibTriCoefAll.esym K (4 * 3) k (LibRSDiag.γ K 4 (LibCharSymDiag.g2 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i)) (LibCharSymDiag.g3 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i))) := by
  refine (LibCharKron.c_kron_sim K 2 3 k (s2 K A) (s2 K P) (s2 K Q) (s3 K B) (s3 K P') (s3 K Q') (LibCharS22Diag.s2_pq K P Q hPQ) (LibCharSymKron.s3_pq K P' Q' hPQ')).symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 4 (kron K (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q')))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 2 3 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 2 3 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j hi hj => LibCharS22Diag.s2_conj3 K P A Q i j hi hj) (dm 4 p).1 (dm 4 q).1 hp1 hq1)) ((fun i j hi hj => LibCharSymKron.s3_conj4 K P' B Q' i j hi hj) (dm 4 p).2 (dm 4 q).2 hp2 hq2))) ?_
  exact c_tri_2_3 K k _ _ hT hU

theorem c_tri_3_1 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (2 * 4) (fl 2 (kron K (s3 K T) U))
      = LibTriCoefAll.esym K (2 * 4) k (LibRSDiag.γ K 2 (LibCharSymDiag.g3 K (fun i => T i i)) (fun i => U i i)) :=
  c_kron_tri_lt K 3 1 k _ _ _ _ (LibSym3Tri.s3_tri K T hT) (t1_tri K U hU) (LibCharTriSym.s3_diag_tri K T hT) (fun _ _ => rfl)

theorem c_trz_3_1 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (2 * 4) (fl 2 (kron K (s3 K A) B))
      = LibTriCoefAll.esym K (2 * 4) k (LibRSDiag.γ K 2 (LibCharSymDiag.g3 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i)) (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i)) := by
  refine (LibCharKron.c_kron_sim K 3 1 k (s3 K A) (s3 K P) (s3 K Q) B P' Q' (LibCharSymKron.s3_pq K P Q hPQ) hPQ').symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 2 (kron K (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q'))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 3 1 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 3 1 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j hi hj => LibCharSymKron.s3_conj4 K P A Q i j hi hj) (dm 2 p).1 (dm 2 q).1 hp1 hq1)) ((fun i j _ _ => rfl) (dm 2 p).2 (dm 2 q).2 hp2 hq2))) ?_
  exact c_tri_3_1 K k _ _ hT hU

theorem c_tri_3_2 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (3 * 4) (fl 3 (kron K (s3 K T) (s2 K U)))
      = LibTriCoefAll.esym K (3 * 4) k (LibRSDiag.γ K 3 (LibCharSymDiag.g3 K (fun i => T i i)) (LibCharSymDiag.g2 K (fun i => U i i))) :=
  c_kron_tri_lt K 3 2 k _ _ _ _ (LibSym3Tri.s3_tri K T hT) (LibSym2Tri.s2_tri K U hU) (LibCharTriSym.s3_diag_tri K T hT) (LibCharTriSym.s2_diag_tri K U hU)

theorem c_trz_3_2 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (3 * 4) (fl 3 (kron K (s3 K A) (s2 K B)))
      = LibTriCoefAll.esym K (3 * 4) k (LibRSDiag.γ K 3 (LibCharSymDiag.g3 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i)) (LibCharSymDiag.g2 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i))) := by
  refine (LibCharKron.c_kron_sim K 3 2 k (s3 K A) (s3 K P) (s3 K Q) (s2 K B) (s2 K P') (s2 K Q') (LibCharSymKron.s3_pq K P Q hPQ) (LibCharS22Diag.s2_pq K P' Q' hPQ')).symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 3 (kron K (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) (s2 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q')))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 3 2 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 3 2 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j hi hj => LibCharSymKron.s3_conj4 K P A Q i j hi hj) (dm 3 p).1 (dm 3 q).1 hp1 hq1)) ((fun i j hi hj => LibCharS22Diag.s2_conj3 K P' B Q' i j hi hj) (dm 3 p).2 (dm 3 q).2 hp2 hq2))) ?_
  exact c_tri_3_2 K k _ _ hT hU

theorem c_tri_3_3 (k : Nat) (T U : Nat → Nat → R) (hT : T 1 0 = K.zero) (hU : U 1 0 = K.zero) :
    LibCharPolyC.c K k (4 * 4) (fl 4 (kron K (s3 K T) (s3 K U)))
      = LibTriCoefAll.esym K (4 * 4) k (LibRSDiag.γ K 4 (LibCharSymDiag.g3 K (fun i => T i i)) (LibCharSymDiag.g3 K (fun i => U i i))) :=
  c_kron_tri_lt K 3 3 k _ _ _ _ (LibSym3Tri.s3_tri K T hT) (LibSym3Tri.s3_tri K U hU) (LibCharTriSym.s3_diag_tri K T hT) (LibCharTriSym.s3_diag_tri K U hU)

theorem c_trz_3_3 (k : Nat) (A P Q B P' Q' : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (hT : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)
    (hPQ' : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P' Q' i j = idM K i j)
    (hU : mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q' 1 0 = K.zero) :
    LibCharPolyC.c K k (4 * 4) (fl 4 (kron K (s3 K A) (s3 K B)))
      = LibTriCoefAll.esym K (4 * 4) k (LibRSDiag.γ K 4 (LibCharSymDiag.g3 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) i i)) (LibCharSymDiag.g3 K (fun i => (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q') i i))) := by
  refine (LibCharKron.c_kron_sim K 3 3 k (s3 K A) (s3 K P) (s3 K Q) (s3 K B) (s3 K P') (s3 K Q') (LibCharSymKron.s3_pq K P Q hPQ) (LibCharSymKron.s3_pq K P' Q' hPQ')).symm.trans ?_
  refine Eq.trans (LibCharDiagz.c_ext_all K k _ _ (fl 4 (kron K (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q)) (s3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P' B) Q')))) (fun p q hp hq => by
    have ⟨hp1, hp2⟩ := LibKronSim.rng2 3 3 p hp
    have ⟨hq1, hq2⟩ := LibKronSim.rng2 3 3 q hq
    show K.mul _ _ = K.mul _ _
    exact congr (congrArg K.mul ((fun i j hi hj => LibCharSymKron.s3_conj4 K P A Q i j hi hj) (dm 4 p).1 (dm 4 q).1 hp1 hq1)) ((fun i j hi hj => LibCharSymKron.s3_conj4 K P' B Q' i j hi hj) (dm 4 p).2 (dm 4 q).2 hp2 hq2))) ?_
  exact c_tri_3_3 K k _ _ hT hU

end LibCharTriSymKron

#print axioms LibCharTriSymKron.c_kron_tri_lt
#print axioms LibCharTriSymKron.c_tri_3_3
#print axioms LibCharTriSymKron.c_trz_2_3
#print axioms LibCharTriSymKron.c_trz_1_2

#print axioms LibCharTriSymKron.t1_tri
#print axioms LibCharTriSymKron.c_tri_1_2
#print axioms LibCharTriSymKron.c_tri_1_3
#print axioms LibCharTriSymKron.c_trz_1_3
#print axioms LibCharTriSymKron.c_tri_2_1
#print axioms LibCharTriSymKron.c_trz_2_1
#print axioms LibCharTriSymKron.c_tri_2_2
#print axioms LibCharTriSymKron.c_trz_2_2
#print axioms LibCharTriSymKron.c_tri_2_3
#print axioms LibCharTriSymKron.c_tri_3_1
#print axioms LibCharTriSymKron.c_trz_3_1
#print axioms LibCharTriSymKron.c_tri_3_2
#print axioms LibCharTriSymKron.c_trz_3_2
#print axioms LibCharTriSymKron.c_trz_3_3
