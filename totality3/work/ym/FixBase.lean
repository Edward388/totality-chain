/-
  ym/FixBase — T45, CL1-b3 (Band0, region of BandP, step 47m-11i): the action near a fixed base configuration is a quadratic form with an explicit absolute
  error.
  x is one configuration for the whole cell, its plaquettes P₀ need not be trivial, |P₀ − 1| ≤ p.  The links are x_l g_l with |g_l − 1| ≤ b, and ℓ_l is any
  coordinate with |g_l − 1 − ℓ_l| ≤ c, |ℓ_l| ≤ d.  L is the covariant curl of ℓ, which is linear in ℓ.
    sq        ||a + e|² − |a|²| ≤ (2 A + E) E for |a| ≤ A, |e| ≤ E
    lin       |curl of the links − L| ≤ 4 c
    plaq      **|2 (1 − re P) − |L + (P₀ − 1)|²| ≤ (2 A + E) E with A = 4 d + p, E = 4 c + 16 b² + 4 b p**
    sum       the same for the sum over a list of plaquettes
  The displacement of the holonomies from the base is a part of ℓ, so no comparison of forms at two holonomies is needed.  With b, d, p of size β^(−1/2) and c of
  size 1 / β the error times β is of size β^(−1/2) for each plaquette.  The number of plaquettes stands in the error of the sum.
  Over every ordered commutative ring with Rt.  Lean 4 core only, no axioms.
-/
import ym.BaseNear
import ym.RadMom

namespace FixBase

open YMChain QBinom UVRec TwistGap SheetSum RectStokes PathShift PlaqMove FlatStep CurlMove
open SU2Char (cN)
open GaussSum (sm)
open PlaqQuad (bk dfp hh_sm)
open PlaqBack (e1 fo)
open BaseNear (nb_qg)
open RadMom (ab ab_add)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem qml (a b c : H4 R) : qm K (qa K a b) c = qa K (qm K a c) (qm K b c) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 u =>
  cases u
  cases c with | mk c0 t =>
  cases t
  apply h4_ext <;> (dsimp only [qa, qm, dot, cr, sc, ad, ng]; lib_ring)
theorem qmr (a b c : H4 R) : qm K c (qa K a b) = qa K (qm K c a) (qm K c b) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 u =>
  cases u
  cases c with | mk c0 t =>
  cases t
  apply h4_ext <;> (dsimp only [qa, qm, dot, cr, sc, ad, ng]; lib_ring)
theorem qgl (a c : H4 R) : qm K (qg K a) c = qg K (qm K a c) := by
  cases a with | mk a0 v =>
  cases v
  cases c with | mk c0 t =>
  cases t
  apply h4_ext <;> (dsimp only [qg, qm, dot, cr, sc, ad, ng]; lib_ring)
theorem qgr (a c : H4 R) : qm K c (qg K a) = qg K (qm K c a) := by
  cases a with | mk a0 v =>
  cases v
  cases c with | mk c0 t =>
  cases t
  apply h4_ext <;> (dsimp only [qg, qm, dot, cr, sc, ad, ng]; lib_ring)

theorem cj_ad (g a b : H4 R) : cj K g (qa K a b) = qa K (cj K g a) (cj K g b) := by
  unfold cj
  rw [qmr, qml]
theorem cj_ng (g a : H4 R) : cj K g (qg K a) = qg K (cj K g a) := by
  unfold cj
  rw [qgr, qgl]

/-- a conjugate and its coordinate -/
theorem cj_df (a g l : H4 R) (u : qn K a = K.one) : qa K (m1 K (cj K a g)) (qg K (cj K a l)) = cj K a (qa K (m1 K g) (qg K l)) := by
  have e : cj K a (qo K) = qo K := by
    unfold cj
    rw [qm_one, inv_r K _ u]
  unfold m1
  rw [cj_ad, cj_ad, cj_ng, cj_ng, e]

theorem cj_nb (a x : H4 R) (c : R) (u : qn K a = K.one) (h : Nb K O x c) : Nb K O (cj K a x) c := by
  refine ⟨h.1, ?_⟩
  have e : qn K (cj K a x) = qn K x := by
    unfold cj
    rw [qn_mul, qn_mul, qn_qc, u]
    generalize qn K x = y
    lib_ring
  rw [e]
  exact h.2

theorem qc_df (g l : H4 R) : qa K (m1 K (qc K g)) (qg K (qc K l)) = qc K (qa K (m1 K g) (qg K l)) := by
  cases g with | mk a0 v =>
  cases v
  cases l with | mk c0 t =>
  cases t
  apply h4_ext <;> (dsimp only [m1, qa, qg, qo, qc, ad, ng]; try lib_ring)

/-- zero -/
def z0 : H4 R := ⟨K.zero, ⟨K.zero, K.zero, K.zero⟩⟩

theorem df_ad (a b c d : H4 R) : qa K (qa K a b) (qg K (qa K c d)) = qa K (qa K a (qg K c)) (qa K b (qg K d)) := by
  cases a with | mk a0 v =>
  cases v
  cases b with | mk b0 u =>
  cases u
  cases c with | mk c0 t =>
  cases t
  cases d with | mk d0 r =>
  cases r
  apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)

theorem df_z (b d : H4 R) : qa K (qa K (z0 K) b) (qg K (qa K (z0 K) d)) = qa K b (qg K d) := by
  cases b with | mk b0 u =>
  cases u
  cases d with | mk d0 r =>
  cases r
  apply h4_ext <;> (dsimp only [z0, qa, qg, ad, ng]; lib_ring)

theorem z_ad (b : H4 R) : qa K (z0 K) b = b := by
  cases b with | mk b0 u =>
  cases u
  apply h4_ext <;> (dsimp only [z0, qa, ad]; lib_ring)

/-- four times -/
def f4 (c : R) : R := K.add (K.add (K.add c c) c) c

variable {A : Type}

/-- **the curl of the coordinates**, linear in ℓ -/
def lq (x l : A → H4 R) (p : A × A × A × A) : H4 R :=
  qa K (qa K (qa K (qa K (z0 K) (cj K (x p.1) (l p.1))) (cj K (qm K (x p.1) (x p.2.1)) (l p.2.1))) (cj K (qm K (x p.1) (x p.2.1)) (qc K (l p.2.2.1))))
    (cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (l p.2.2.2)))

variable (rt : Rt K O)

include rt in
theorem lin (x g l : A → H4 R) (ux : ∀ i, qn K (x i) = K.one) (c : R) (hl : ∀ i, Nb K O (qa K (m1 K (g i)) (qg K (l i))) c) (p : A × A × A × A) :
    Nb K O (qa K (cu K (hh K x g p)) (qg K (lq K x l p))) (f4 K c) := by
  have u2 := un_mul K _ _ (ux p.1) (ux p.2.1)
  have u3 := un_mul K _ _ u2 (show qn K (qc K (x p.2.2.1)) = K.one by rw [qn_qc]; exact ux _)
  show Nb K O (qa K (qa K (qa K (qa K (qa K (z0 K) (m1 K (cj K (x p.1) (g p.1)))) (m1 K (cj K (qm K (x p.1) (x p.2.1)) (g p.2.1)))) (m1 K (cj K (qm K (x p.1) (x p.2.1)) (qc K (g p.2.2.1)))))
    (m1 K (cj K (qm K (qm K (x p.1) (x p.2.1)) (qc K (x p.2.2.1))) (qc K (g p.2.2.2))))) (qg K (lq K x l p))) (f4 K c)
  unfold lq
  rw [df_ad, df_ad, df_ad, df_z, cj_df K _ _ _ (ux p.1), cj_df K _ _ _ u2, cj_df K _ _ _ u2, cj_df K _ _ _ u3, qc_df, qc_df]
  exact nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (cj_nb K O _ _ _ (ux p.1) (hl _)) (cj_nb K O _ _ _ u2 (hl _))) (cj_nb K O _ _ _ u2 (nb_qc K O _ _ (hl _))))
    (cj_nb K O _ _ _ u3 (nb_qc K O _ _ (hl _)))

include rt in
theorem lq_nb (x l : A → H4 R) (ux : ∀ i, qn K (x i) = K.one) (d : R) (hl : ∀ i, Nb K O (l i) d) (p : A × A × A × A) : Nb K O (lq K x l p) (f4 K d) := by
  have u2 := un_mul K _ _ (ux p.1) (ux p.2.1)
  have u3 := un_mul K _ _ u2 (show qn K (qc K (x p.2.2.1)) = K.one by rw [qn_qc]; exact ux _)
  unfold lq
  rw [z_ad]
  exact nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (cj_nb K O _ _ _ (ux p.1) (hl _)) (cj_nb K O _ _ _ u2 (hl _))) (cj_nb K O _ _ _ u2 (nb_qc K O _ _ (hl _))))
    (cj_nb K O _ _ _ u3 (nb_qc K O _ _ (hl _)))

/-- the absolute error -/
def ea (a e : R) : R := K.mul (K.add (K.add a a) e) e

theorem ip_ng (a e : H4 R) : ip K a (qg K e) = K.neg (ip K a e) := by
  cases a with | mk a0 v =>
  cases v
  cases e with | mk c0 t =>
  cases t
  dsimp only [ip, qm, qc, qg, dot, ad, ng]
  lib_ring

include rt in
/-- **the square of a sum, absolutely** -/
theorem sq (a e : H4 R) (α ε : R) (h : Nb K O a α) (h' : Nb K O e ε) : ab K O (K.add (qn K (qa K a e)) (K.neg (qn K a))) (ea K α ε) := by
  have i : O.le (ip K a e) (K.mul α ε) := w_le K O rt _ _ (nb_mul K O _ _ _ _ (nb_qc K O a α h) h')
  have j : O.le (ip K a (qg K e)) (K.mul α ε) := w_le K O rt _ _ (nb_mul K O _ _ _ _ (nb_qc K O a α h) (nb_qg K O e ε h'))
  rw [ip_ng] at j
  have n := qn0 K O e
  have s := O.mul_nonneg _ _ h'.1 h'.1
  have k := h'.2
  rw [qn_add]
  generalize ip K a e = z at i j ⊢
  generalize qn K e = y at n k ⊢
  generalize qn K a = x
  constructor
  · refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ i) (to_sub K O _ _ i)) (to_sub K O _ _ k)) ?_
    unfold ea
    lib_ring
  · refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ j) (to_sub K O _ _ j)) (nn_add K O _ _ n s)) ?_
    unfold ea
    lib_ring

theorem spl (m f c l q : H4 R) (h : f = qa K c q) : qa K (qa K m (qg K f)) (qa K c (qg K l)) = qa K m (qg K (qa K l q)) := by
  rw [h]
  cases m with | mk a0 v =>
  cases v
  cases c with | mk b0 u =>
  cases u
  cases l with | mk c0 t =>
  cases t
  cases q with | mk d0 r =>
  cases r
  apply h4_ext <;> (dsimp only [qa, qg, ad, ng]; lib_ring)

section
variable (h1 : O.le K.zero K.one) (b c d p : R) (b0 : O.le K.zero b) (x g l : A → H4 R) (ux : ∀ i, qn K (x i) = K.one) (hg : ∀ i, Sm K O b (g i))
  (hl : ∀ i, Nb K O (qa K (m1 K (g i)) (qg K (l i))) c) (hd : ∀ i, Nb K O (l i) d)

/-- the form of one plaquette -/
def fq (q : A × A × A × A) : R := qn K (qa K (lq K x l q) (m1 K (plq K x q)))
/-- the error of one plaquette -/
def er : R := ea K (K.add (f4 K d) p) (K.add (e1 K b p) (f4 K c))

include rt h1 b0 ux hg hl hd in
/-- **one plaquette** -/
theorem plaq (q : A × A × A × A) (f : Nb K O (m1 K (plq K x q)) p) : ab K O (K.add (dfp K x g q) (K.neg (fq K x l q))) (er K b c d p) := by
  obtain ⟨e, n⟩ := PlaqBack.core K O rt h1 b p b0 x g ux hg q f
  have n0 : O.le K.zero (e1 K b p) := by
    have b2 := O.mul_nonneg _ _ b0 b0
    exact nn_add K O _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 16) b2) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 4) b0) f.1)
  have t := nb_add K O rt _ _ _ _ ⟨n0, n⟩ (lin K O rt x g l ux c hl q)
  rw [spl K _ (fo K x g q) (cu K (hh K x g q)) (lq K x l q) (m1 K (plq K x q)) rfl] at t
  have s := sq K O rt _ _ _ _ (nb_add K O rt _ _ _ _ (lq_nb K O rt x l ux d hd q) f) t
  rw [bk, ← e] at s
  exact s

include rt h1 b0 ux hg hl hd in
/-- **the sum over the plaquettes** -/
theorem sum : ∀ P : List (A × A × A × A), (∀ q, q ∈ P → Nb K O (m1 K (plq K x q)) p) →
    ab K O (K.add (sm K (dfp K x g) P) (K.neg (sm K (fq K x l) P))) (K.mul (cN K P.length) (er K b c d p))
  | [], _ => by
    constructor
    · exact of_cert K O _ _ _ (O.le_refl K.zero) (by
        show K.add (K.mul K.zero (er K b c d p)) (K.neg (K.add K.zero (K.neg K.zero))) = K.zero
        lib_ring)
    · exact of_cert K O _ _ _ (O.le_refl K.zero) (by
        show K.add (K.mul K.zero (er K b c d p)) (K.neg (K.neg (K.add K.zero (K.neg K.zero)))) = K.zero
        lib_ring)
  | q :: P, h => by
    have i := sum P (fun r hr => h r (List.Mem.tail _ hr))
    have j := plaq K O rt h1 b c d p b0 x g l ux hg hl hd q (h q (List.Mem.head _))
    have t := ab_add K O _ _ _ _ j i
    have e : K.add (K.add (dfp K x g q) (K.neg (fq K x l q))) (K.add (sm K (dfp K x g) P) (K.neg (sm K (fq K x l) P))) =
        K.add (sm K (dfp K x g) (q :: P)) (K.neg (sm K (fq K x l) (q :: P))) := by
      show _ = K.add (K.add (dfp K x g q) (sm K (dfp K x g) P)) (K.neg (K.add (fq K x l q) (sm K (fq K x l) P)))
      lib_ring
    have e' : K.add (er K b c d p) (K.mul (cN K P.length) (er K b c d p)) = K.mul (cN K (q :: P).length) (er K b c d p) := by
      show _ = K.mul (K.add K.one (cN K P.length)) (er K b c d p)
      lib_ring
    rw [e, e'] at t
    exact t
end

end FixBase
#print axioms FixBase.qml
#print axioms FixBase.qmr
#print axioms FixBase.qgl
#print axioms FixBase.qgr
#print axioms FixBase.cj_ad
#print axioms FixBase.cj_ng
#print axioms FixBase.cj_df
#print axioms FixBase.cj_nb
#print axioms FixBase.qc_df
#print axioms FixBase.df_ad
#print axioms FixBase.df_z
#print axioms FixBase.z_ad
#print axioms FixBase.lin
#print axioms FixBase.lq_nb
#print axioms FixBase.ip_ng
#print axioms FixBase.sq
#print axioms FixBase.spl
#print axioms FixBase.plaq
#print axioms FixBase.sum
