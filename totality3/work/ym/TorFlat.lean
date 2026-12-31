/-
  ym/TorFlat — T45, CL1-b3 (Band0, region of BandP, step 47m-15ch): on a four-dimensional torus, a configuration which is 1 on a tree and has small plaquettes is near the
  constant configuration of its four holonomies.
  The sides ℓ μ ≤ L may be different; H μ is the holonomy at 0 in the comb gauge g of ym/CombGauge; Fu q n s says that q is a product of n unit quaternions of defect ≤ s.
    run hol_all com    ym/TorusNear and ym/TorusComb for different sides: H μ is nearly constant, and **the commutator of H μ and H ν is a product of 16 L² factors**
    tree     if every site z of the box but 0 has a parent z' with κ z' < κ z and the link from z' to z is 1, then **g(z) is a product of κ z · 3 L factors**
    lk_in    so a link which does not wrap is a product of 2 n·3L + 3 L factors, n the largest κ
    lk_wr    **and a link which wraps in the direction μ is H μ up to 2 n·3L + 3 L + 32 L² factors**
    flat     **|U − 1|² ≤ N² s for the first and |U H μ* − 1|² ≤ N² s for the second**
  This is ym/FibFlat for the whole box and any tree.  N is a polynomial in the side.  The four H μ commute only up to an error, and the finite list of bases for the upper
  bound of the partition function is not made here; BandP, Band0 and T45 stay open.
  Over every ordered commutative ring, no division.  Lean 4 core only, no axioms.
-/
import ym.TorusNear
import ym.FibNear

namespace TorFlat

open YMChain QBinom UVRec TwistGap SheetSum RectStokes CombGauge TorusComb TorusNear
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (s : R)

/-! ## algebra -/

theorem com0 (x y a b : H4 R) (ux : qn K x = K.one) (ua : qn K a = K.one) (w : qm K b x = qm K a y) :
    qm K (qc K (qm K a (qc K x))) (qm K b (qc K y)) = qm K (qm K x y) (qc K (qm K y x)) := by
  have k : b = qm K (qm K a y) (qc K x) := by rw [← w, qm_assoc, inv_r K x ux, qm_one]
  rw [k, qc_qm, qc_qm, qcc]
  repeat rw [qm_assoc]
  rw [can K a _ ua]

theorem wrap0 (g x h H : H4 R) (hg : qn K g = K.one) (hh : qn K h = K.one) (hH : qn K H = K.one) :
    qm K (qm K (qc K g) (qm K (qm K (qm K g x) (qc K h)) (qc K H))) (cj K H h) = qm K x (qc K H) := by
  unfold RectStokes.cj
  repeat rw [qm_assoc]
  rw [can K g _ hg, can K H _ hH, can K h _ hh]

/-! ## the holonomies -/

section
variable (U : Nat → Nat → Nat → Nat → Nat → H4 R) (hU : ∀ i j k l μ, qn K (U i j k l μ) = K.one) (l : Nat → Nat) (L : Nat) (hl : ∀ μ, l μ ≤ L)

/-- the holonomy of the direction μ seen from z -/
abbrev Hs (μ : Nat) (z : Pt) : H4 R := hol K (Pc K U) (fun ρ z => sft (l ρ) z ρ) μ z

include hU

theorem uPc (z : Pt) : qn K (Pc K U z) = K.one := u3 K U hU _ _ _ _

theorem uH (μ : Nat) (z : Pt) : qn K (Hs K U l μ z) = K.one := hol_un K (Pc K U) (fun ρ z => sft (l ρ) z ρ) (uPc K U hU) μ z

variable (per : ∀ z ρ μ, Uc U (sft (l ρ) z ρ) μ = Uc U z μ) (hs : Sm K O s U)
include hl per hs

theorem run (μ ν : Nat) (z : Pt) (hz : ht z ≤ L + L) (m : Nat) (hm : m ≤ L) : Fu K O (qm K (Hs K U l μ (sft m z ν)) (qc K (Hs K U l μ z))) (L * (4 * L + 4 * L)) s := by
  have a := hol_it K O s (Pc K U) (Uc U) (fun z μ => sft 1 z μ) (fun ρ z => sft (l ρ) z ρ) (uPc K U hU) (fun z μ => hU _ _ _ _ _) μ ν z
    (fun z => per z μ ν) (fun z => sft_com (l μ) 1 z μ ν) (4 * L) m (fun i hi => by
      rw [it_sft]
      have a1 : ht (sft i z ν) ≤ L + L + L := Nat.le_trans (ht_sft i z ν) (Nat.add_le_add hz (Nat.le_trans (Nat.le_of_lt hi) hm))
      have a2 : L + L + L + L = 4 * L := by lib_nat
      exact ⟨fu_mono K O s _ _ _ (vlk K O s U hU hs _ ν) (by
          rw [← a2]
          exact Nat.le_trans a1 (Nat.le_add_right _ _)),
        fu_mono K O s _ _ _ (vlk K O s U hU hs _ ν) (by
          rw [← a2]
          exact Nat.le_trans (ht_sft (l μ) _ μ) (Nat.add_le_add a1 (hl μ)))⟩)
  rw [it_sft] at a
  exact fu_mono K O s _ _ _ a (Nat.mul_le_mul_right _ hm)

theorem hol_all (μ i j k n : Nat) (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L) (hn : n ≤ L) :
    Fu K O (qm K (Hs K U l μ (i, j, k, n)) (qc K (Hs K U l μ (0, 0, 0, 0)))) (32 * (L * L)) s := by
  have un := uH K U hU l μ
  have r0 := run K O s U hU l L hl per hs μ 0 (0, 0, 0, 0) (Nat.zero_le _) i hi
  have r1 := run K O s U hU l L hl per hs μ 1 (i, 0, 0, 0) (Nat.zero_le _) j hj
  have h1 : ht (i, j, 0, 0) ≤ L + L := by
    show 0 + (0 + j) ≤ L + L
    rw [Nat.zero_add, Nat.zero_add]
    exact Nat.le_trans hj (Nat.le_add_right _ _)
  have h2 : ht (i, j, k, 0) ≤ L + L := by
    show 0 + (k + j) ≤ L + L
    rw [Nat.zero_add]
    exact Nat.add_le_add hk hj
  have r2 := run K O s U hU l L hl per hs μ 2 (i, j, 0, 0) h1 k hk
  have r3 := run K O s U hU l L hl per hs μ 3 (i, j, k, 0) h2 n hn
  have e0 : sft i (0, 0, 0, 0) 0 = (i, 0, 0, 0) := congrArg (fun t => (t, 0, 0, 0)) (Nat.zero_add i)
  have e1 : sft j (i, 0, 0, 0) 1 = (i, j, 0, 0) := congrArg (fun t => (i, t, 0, 0)) (Nat.zero_add j)
  have e2 : sft k (i, j, 0, 0) 2 = (i, j, k, 0) := congrArg (fun t => (i, j, t, 0)) (Nat.zero_add k)
  have e3 : sft n (i, j, k, 0) 3 = (i, j, k, n) := congrArg (fun t => (i, j, k, t)) (Nat.zero_add n)
  rw [e0] at r0
  rw [e1] at r1
  rw [e2] at r2
  rw [e3] at r3
  have t := tele K O s _ _ _ _ _ (un _) r3 (tele K O s _ _ _ _ _ (un _) r2 (tele K O s _ _ _ _ _ (un _) r1 r0))
  refine fu_mono K O s _ _ _ t (Nat.le_of_eq ?_)
  lib_nat

/-- **the holonomies nearly commute** -/
theorem com (μ ν : Nat) : Fu K O (qm K (qm K (Hs K U l μ (0, 0, 0, 0)) (Hs K U l ν (0, 0, 0, 0))) (qc K (qm K (Hs K U l ν (0, 0, 0, 0)) (Hs K U l μ (0, 0, 0, 0))))) (16 * (L * L)) s := by
  have a := run K O s U hU l L hl per hs μ ν (0, 0, 0, 0) (Nat.zero_le _) (l ν) (hl ν)
  have b := run K O s U hU l L hl per hs ν μ (0, 0, 0, 0) (Nat.zero_le _) (l μ) (hl μ)
  have m := fu_mul K O s _ _ _ _ (fu_inv K O s _ _ a) b
  have w : qm K (Hs K U l ν (sft (l μ) (0, 0, 0, 0) μ)) (Hs K U l μ (0, 0, 0, 0)) = qm K (Hs K U l μ (sft (l ν) (0, 0, 0, 0) ν)) (Hs K U l ν (0, 0, 0, 0)) := by
    show qm K (qm K (Pc K U (sft (l ν) (sft (l μ) (0, 0, 0, 0) μ) ν)) (qc K (Pc K U (sft (l μ) (0, 0, 0, 0) μ)))) (qm K (Pc K U (sft (l μ) (0, 0, 0, 0) μ)) (qc K (Pc K U (0, 0, 0, 0)))) =
      qm K (qm K (Pc K U (sft (l μ) (sft (l ν) (0, 0, 0, 0) ν) μ)) (qc K (Pc K U (sft (l ν) (0, 0, 0, 0) ν)))) (qm K (Pc K U (sft (l ν) (0, 0, 0, 0) ν)) (qc K (Pc K U (0, 0, 0, 0))))
    rw [qm_assoc, can K _ _ (uPc K U hU _), qm_assoc, can K _ _ (uPc K U hU _), sft_com (l ν) (l μ) (0, 0, 0, 0) ν μ]
  rw [com0 K _ _ _ _ (uH K U hU l μ _) (uH K U hU l μ _) w] at m
  exact fu_mono K O s _ _ _ m (Nat.le_of_eq (by lib_nat))

/-! ## the tree -/

variable (S : Pt → Prop) (hS : ∀ z, S z → z.1 ≤ L ∧ z.2.1 ≤ L ∧ z.2.2.1 ≤ L ∧ z.2.2.2 ≤ L) (κ : Pt → Nat)
  (hT : ∀ z, S z → z = (0, 0, 0, 0) ∨ ∃ ν z', S z' ∧ κ z' < κ z ∧ sft 1 z' ν = z ∧ Uc U z' ν = qo K)

omit hU hl per hs in
include hS in
theorem hts (z : Pt) (h : S z) : ht z ≤ 3 * L := by
  have a := hS z h
  exact Nat.le_trans (Nat.add_le_add a.2.2.2 (Nat.add_le_add a.2.2.1 a.2.1)) (Nat.le_of_eq (by lib_nat))

omit hl per in
include hS hT in
/-- **the comb gauge is near 1** -/
theorem tree : ∀ n z, S z → κ z ≤ n → Fu K O (Pc K U z) (n * (3 * L)) s := fun n => by
  have r : ∀ N, Fu K O (Pc K U (0, 0, 0, 0)) N s := fun N => fu_mono K O s _ _ _ (fu_nil K O s) (Nat.zero_le _)
  induction n with
  | zero =>
    intro z h k
    cases hT z h with
    | inl e =>
      rw [e]
      exact r _
    | inr e =>
      obtain ⟨_, _, _, h2, _⟩ := e
      exact absurd (Nat.lt_of_lt_of_le h2 k) (Nat.not_lt_zero _)
  | succ n ih =>
    intro z h k
    cases hT z h with
    | inl e =>
      rw [e]
      exact r _
    | inr e =>
      obtain ⟨ν, z', h1, h2, h3, h4⟩ := e
      have i := ih z' h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 k))
      have v := fu_mono K O s _ _ _ (vlk K O s U hU hs z' ν) (hts L S hS z' h1)
      have e : V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) z' ν = qm K (Pc K U z') (qc K (Pc K U z)) := by
        show qm K (qm K (Pc K U z') (Uc U z' ν)) (qc K (Pc K U (sft 1 z' ν))) = _
        rw [h3, h4, qm_one]
      rw [e] at v
      have m := fu_mul K O s _ _ _ _ (fu_inv K O s _ _ v) i
      rw [qc_qm, qcc, FibNear.undo K _ _ (uPc K U hU z')] at m
      exact fu_mono K O s _ _ _ m (Nat.le_of_eq (by lib_nat))

variable (n : Nat) (hn : ∀ z, S z → κ z ≤ n)

omit hl per in
include hS hT hn in
/-- **a link which does not wrap** -/
theorem lk_in (z : Pt) (μ : Nat) (h : S z) (h' : S (sft 1 z μ)) : Fu K O (Uc U z μ) (n * (3 * L) + 3 * L + n * (3 * L)) s := by
  have v := fu_mono K O s _ _ _ (vlk K O s U hU hs z μ) (hts L S hS z h)
  have a := fu_mul K O s _ _ _ _ (fu_mul K O s _ _ _ _ (fu_inv K O s _ _ (tree K O s U hU L hs S hS κ hT n z h (hn z h))) v) (tree K O s U hU L hs S hS κ hT n _ h' (hn _ h'))
  have e := FibNear.back K _ _ (Uc U z μ) (uPc K U hU z) (uPc K U hU (sft 1 z μ))
  exact Eq.mp (congrArg (fun q => Fu K O q (n * (3 * L) + 3 * L + n * (3 * L)) s) e) a

include hS hT hn in
/-- **a link which wraps** -/
theorem lk_wr (z w : Pt) (μ : Nat) (h : S z) (h' : S w) (e : sft 1 z μ = sft (l μ) w μ) :
    Fu K O (qm K (Uc U z μ) (qc K (Hs K U l μ (0, 0, 0, 0)))) (n * (3 * L) + (3 * L + 32 * (L * L)) + n * (3 * L)) s := by
  have b := hS w h'
  have v := fu_mono K O s _ _ _ (vlk K O s U hU hs z μ) (hts L S hS z h)
  have m := fu_mul K O s _ _ _ _ v (hol_all K O s U hU l L hl per hs μ w.1 w.2.1 w.2.2.1 w.2.2.2 b.1 b.2.1 b.2.2.1 b.2.2.2)
  have q : qm K (V K (Pc K U) (Uc U) (fun z μ => sft 1 z μ) z μ) (qm K (Hs K U l μ w) (qc K (Hs K U l μ (0, 0, 0, 0)))) =
      qm K (qm K (qm K (Pc K U z) (Uc U z μ)) (qc K (Pc K U w))) (qc K (Hs K U l μ (0, 0, 0, 0))) := by
    generalize qc K (Hs K U l μ (0, 0, 0, 0)) = h
    show qm K (qm K (qm K (Pc K U z) (Uc U z μ)) (qc K (Pc K U (sft 1 z μ)))) (qm K (qm K (Pc K U (sft (l μ) w μ)) (qc K (Pc K U w))) h) = _
    rw [e]
    have u : qn K (Pc K U (sft (l μ) w μ)) = K.one := uPc K U hU _
    generalize Pc K U (sft (l μ) w μ) = p at u ⊢
    repeat rw [qm_assoc]
    rw [can K p _ u]
  have m' := Eq.mp (congrArg (fun q => Fu K O q (3 * L + 32 * (L * L)) s) q) m
  have a := fu_mul K O s _ _ _ _ (fu_mul K O s _ _ _ _ (fu_inv K O s _ _ (tree K O s U hU L hs S hS κ hT n z h (hn z h))) m')
    (fu_cj K O s (Hs K U l μ (0, 0, 0, 0)) _ _ (uH K U hU l μ _) (tree K O s U hU L hs S hS κ hT n w h' (hn w h')))
  rw [wrap0 K _ _ _ _ (uPc K U hU z) (uPc K U hU w) (uH K U hU l μ _)] at a
  exact a

/-- the number of factors -/
def Nt (n L : Nat) : Nat := n * (3 * L) + (3 * L + 32 * (L * L)) + n * (3 * L)

include hS hT hn in
/-- **the configuration is near the base given by its four holonomies, and these nearly commute** -/
theorem flat (h1 : O.le K.zero K.one) (s0 : O.le K.zero s) :
    (∀ z μ, S z → S (sft 1 z μ) → O.le (df K (Uc U z μ)) (K.mul (cN K (Nt n L * Nt n L)) s)) ∧
    (∀ z w μ, S z → S w → sft 1 z μ = sft (l μ) w μ → O.le (df K (qm K (Uc U z μ) (qc K (Hs K U l μ (0, 0, 0, 0))))) (K.mul (cN K (Nt n L * Nt n L)) s)) ∧
    ∀ μ ν, O.le (df K (qm K (qm K (Hs K U l μ (0, 0, 0, 0)) (Hs K U l ν (0, 0, 0, 0))) (qc K (qm K (Hs K U l ν (0, 0, 0, 0)) (Hs K U l μ (0, 0, 0, 0))))))
      (K.mul (cN K (16 * (L * L) * (16 * (L * L)))) s) :=
  ⟨fun z μ h h' => fu_df K O s h1 s0 _ _ (fu_mono K O s _ _ _ (lk_in K O s U hU L hs S hS κ hT n hn z μ h h')
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ _) _) _)),
    fun z w μ h h' e => fu_df K O s h1 s0 _ _ (lk_wr K O s U hU l L hl per hs S hS κ hT n hn z w μ h h' e),
    fun μ ν => fu_df K O s h1 s0 _ _ (com K O s U hU l L hl per hs μ ν)⟩

end

end TorFlat
#print axioms TorFlat.com0
#print axioms TorFlat.wrap0
#print axioms TorFlat.uPc
#print axioms TorFlat.uH
#print axioms TorFlat.run
#print axioms TorFlat.hol_all
#print axioms TorFlat.com
#print axioms TorFlat.hts
#print axioms TorFlat.tree
#print axioms TorFlat.lk_in
#print axioms TorFlat.lk_wr
#print axioms TorFlat.flat
