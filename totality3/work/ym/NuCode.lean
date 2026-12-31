/-
  ym/NuCode — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8m, part 4): the kernel of the box in the numbering of the
  links used by ym/SliceTree (the tree first, then the three closing links, then the others).
    nu_un     every number is the number of one link, so that the numbering nu is a coding of the links (cN)
    Pn, Tn    the plaquettes and the time links in this numbering
    re_tr     **the trace of the powers of the kernel kerB of the box is that of the kernel with Pn and Tn**, when the signs are all 1
  Lean 4 core only, no axioms.
-/
import ym.RenKer
import ym.SliceTree
import ym.TrBox

namespace NuCode

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer Recode RenKer LatKer
open BoxKer (Tr In up3 up3_in si li sts3 sts3_in pl3 pl3_all pq Ps Ts kerB ps_lt ts_lt)
open TwistBox (rg rg_lt fm mem_fm)
open SliceTree (nu un td dz td_lt dz_in dz_si nu_c nu_t nu_r un_lo un_mi un_hi nu_lt un_nu xi ix)
open BoxMap (dm dm_spec)
open UnitAct (lq)
open TrBox (C3)
open GBox (ss_fm lq_eq ccast)

theorem lt2 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) : ∀ j, j < 2 → P j
  | 0, _ => h0
  | 1, _ => h1
  | j + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 j))

theorem ix_xi (d : Nat) (hd : d < 3) (j : Nat) (hj : j < 2) : xi d j < 3 ∧ xi d j ≠ d ∧ ix d (xi d j) = j :=
  TrBox.lt3 (fun d => xi d j < 3 ∧ xi d j ≠ d ∧ ix d (xi d j) = j)
    (lt2 (fun j => xi 0 j < 3 ∧ xi 0 j ≠ 0 ∧ ix 0 (xi 0 j) = j) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ j hj)
    (lt2 (fun j => xi 1 j < 3 ∧ xi 1 j ≠ 1 ∧ ix 1 (xi 1 j) = j) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ j hj)
    (lt2 (fun j => xi 2 j < 3 ∧ xi 2 j ≠ 2 ∧ ix 2 (xi 2 j) = j) ⟨by decide, by decide, rfl⟩ ⟨by decide, by decide, rfl⟩ j hj) d hd

section
variable (L : Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1)

include hV in
/-- **every number is the number of a link** -/
theorem nu_un (k : Nat) (hk : k < m + m + 3 + m) : In L (dz L (un L m k).1) ∧ (un L m k).2 < 3 ∧ nu L m (dz L (un L m k).1) (un L m k).2 = k := by
  cases Nat.lt_or_ge k m with
  | inl h =>
    obtain ⟨i1, i2⟩ := dz_in L m hV k (Nat.lt_succ_of_lt h)
    rw [un_lo L m k h]
    refine ⟨i1, td_lt L _, ?_⟩
    show nu L m (dz L k) (td L (dz L k)) = k
    rw [nu_t L m (dz L k) _ (by rw [i2]; exact Nat.ne_of_lt h) rfl, i2]
  | inr g =>
    obtain ⟨r, er⟩ := LibNatSub.le_ex g
    cases Nat.lt_or_ge r 3 with
    | inl h =>
      obtain ⟨i1, i2⟩ := dz_in L m hV m (Nat.lt_succ_self m)
      rw [er, un_mi L m r h]
      refine ⟨i1, h, ?_⟩
      show nu L m (dz L m) r = m + r
      rw [nu_c L m (dz L m) r i2]
    | inr g' =>
      obtain ⟨q, eq⟩ := LibNatSub.le_ex g'
      have ek : k = m + 3 + q := by
        rw [er, eq]
        exact (Nat.add_assoc m 3 q).symm
      obtain ⟨d1, d2⟩ := dm_spec 2 (by decide) q
      have hi : (dm 2 q).1 < m := by
        cases Nat.lt_or_ge (dm 2 q).1 m with
        | inl a => exact a
        | inr a =>
          have a2 : m * 2 ≤ q := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right 2 a) (Nat.le_add_right _ _)) (Nat.le_of_eq d2.symm)
          have a3 : m + m + 3 + m ≤ k := by
            rw [ek, show m + m + 3 + m = m + 3 + m * 2 by lib_nat]
            exact Nat.add_le_add_left a2 _
          exact absurd hk (Nat.not_lt_of_le a3)
      obtain ⟨i1, i2⟩ := dz_in L m hV (dm 2 q).1 (Nat.lt_succ_of_lt hi)
      obtain ⟨x1, x2, x3⟩ := ix_xi (td L (dz L (dm 2 q).1)) (td_lt L _) (dm 2 q).2 d1
      rw [ek, un_hi L m q]
      refine ⟨i1, x1, ?_⟩
      show nu L m (dz L (dm 2 q).1) (xi (td L (dz L (dm 2 q).1)) (dm 2 q).2) = m + 3 + q
      rw [nu_r L m _ _ (by rw [i2]; exact Nat.ne_of_lt hi) x2, i2, x3, ← d2]

/-- the links of the box -/
abbrev Ln (k : Tr × Nat) : Prop := In L k.1 ∧ k.2 < 3

/-- **the coding nu** -/
def cN : Cod (Tr × Nat) (Ln L) (m + m + 3 + m) where
  enc := fun k => nu L m k.1 k.2
  dec := fun d => (dz L (un L m d).1, (un L m d).2)
  lt := fun k h => nu_lt L m hV k.1 h.1 k.2 h.2
  val := fun d h => ⟨(nu_un L m hV d h).1, (nu_un L m hV d h).2.1⟩
  de := fun k h => by
    show (dz L (un L m (nu L m k.1 k.2)).1, (un L m (nu L m k.1 k.2)).2) = k
    rw [un_nu L m hV k.1 h.1 k.2 h.2]
    show (dz L (si L k.1), k.2) = k
    rw [dz_si L k.1 h.1]
  ed := fun d h => (nu_un L m hV d h).2.2

/-- the coding of ym/BoxKer -/
def cL : Cod (Tr × Nat) (Ln L) (L.1 * L.2.1 * L.2.2 * 3) := cprod (C3 L) (cnat 3)

/-- the plaquettes of the slice, with the sign 1 -/
def Pn : List Pq := fm (fun z => fm (fun p => [((ratR.one : Q), nu L m z p.1, nu L m (up3 L z p.1) p.2, nu L m (up3 L z p.2) p.1, nu L m z p.2)]) pl3) (sts3 L)
/-- the links and the time links at their ends -/
def Tn : List (Nat × Nat × Nat) := fm (fun z => fm (fun μ => [(nu L m z μ, si L z, si L (up3 L z μ))]) (rg 3)) (sts3 L)

include hV in
theorem pn_lt (e : Pq) (h : e ∈ Pn L m) : Lt (m + m + 3 + m) e := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨p, hp, h⟩ := mem_fm _ _ _ h
  have iz := sts3_in L z hz
  have b : p.1 < 3 ∧ p.2 < 3 := pl3_all (fun p => p.1 < 3 ∧ p.2 < 3) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p hp
  cases h with
  | head => exact ⟨nu_lt L m hV z iz _ b.1, nu_lt L m hV _ (up3_in L z iz _) _ b.2, nu_lt L m hV _ (up3_in L z iz _) _ b.1, nu_lt L m hV z iz _ b.2⟩
  | tail _ h' => nomatch h'

include hV in
theorem tn_lt (τ : Nat × Nat × Nat) (h : τ ∈ Tn L m) : τ.1 < m + m + 3 + m ∧ τ.2.1 < m + 1 ∧ τ.2.2 < m + 1 := by
  obtain ⟨z, hz, h⟩ := mem_fm _ _ _ h
  obtain ⟨μ, hμ, h⟩ := mem_fm _ _ _ h
  have iz := sts3_in L z hz
  cases h with
  | head => exact ⟨nu_lt L m hV z iz μ (rg_lt _ _ hμ), SliceTree.si_m L m hV z iz, SliceTree.si_m L m hV _ (up3_in L z iz μ)⟩
  | tail _ h' => nomatch h'

/-- two sums over the sites and a list of directions -/
theorem two {X Y Y' : Type} (F : Y → Q) (F' : Y' → Q) (A : Tr → X → Y) (B : Tr → X → Y') (l : List X)
    (h : ∀ z, In L z → ∀ p, p ∈ l → F (A z p) = F' (B z p)) :
    ss F (fm (fun z => fm (fun p => [A z p]) l) (sts3 L)) = ss F' (fm (fun z => fm (fun p => [B z p]) l) (sts3 L)) := by
  rw [ss_fm, ss_fm]
  refine ss_ext _ _ _ (fun z hz => ?_)
  rw [ss_fm, ss_fm]
  exact ss_ext _ _ _ (fun p hp => congrArg (fun a => ratR.add a ratR.zero) (h z (sts3_in L z hz) p hp))

theorem cast (σ : Tr → Nat × Nat → Q) (N : Nat) (g : Q) (j M S : Nat) (hM : L.1 * L.2.1 * L.2.2 = M) (hS : L.1 * L.2.1 * L.2.2 * 3 = S) :
    tr (L.1 * L.2.1 * L.2.2 * 3) (kp (L.1 * L.2.1 * L.2.2 * 3) (kerB L N g σ) j) = tr S (kp S (ker M S N g (Ps L σ) (Ts L)) j) := by
  subst hM
  subst hS
  rfl

include hV in
theorem dim : L.1 * L.2.1 * L.2.2 * 3 = m + m + 3 + m := by
  rw [hV]
  lib_nat

/-- the coding of ym/BoxKer with the number of links written as in ym/SliceTree -/
def cB : Cod (Tr × Nat) (Ln L) (m + m + 3 + m) := ccast (dim L m hV) (cL L)

/-- the value of a link before and after the renumbering -/
theorem lqr (c : Cf) (hc : c.length = m + m + 3 + m) (z : Tr) (hz : In L z) (μ : Nat) (hμ : μ < 3) :
    lq c (li L z μ) = lq (rn (cN L m hV) (cB L m hV) c) (nu L m z μ) := by
  have hl : li L z μ < c.length := by
    rw [hc]
    exact (cB L m hV).lt (z, μ) ⟨hz, hμ⟩
  exact (lq_eq c (rn (cN L m hV) (cB L m hV) c) (nu L m z μ) (li L z μ) hl (by rw [rn_len]; exact nu_lt L m hV z hz μ hμ)
    (rn_gt (cN L m hV) (cB L m hV) c hc (z, μ) ⟨hz, hμ⟩).symm).symm

/-- **the two kernels have the same values** -/
theorem rel (σ : Tr → Nat × Nat → Q) (h1 : ∀ z p, σ z p = ratR.one) (N : Nat) (g : Q) :
    Rn (cN L m hV) (cB L m hV) (ker (m + 1) (m + m + 3 + m) N g (Ps L σ) (Ts L)) (ker (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m)) := fun x y hx hy ux uy => by
  have hS := dim L m hV
  have hP : ∀ e, e ∈ Ps L σ → Lt (m + m + 3 + m) e := fun e he => hS ▸ ps_lt L σ e he
  have hT : ∀ τ, τ ∈ Ts L → τ.1 < m + m + 3 + m ∧ τ.2.1 < m + 1 ∧ τ.2.2 < m + 1 := fun τ hτ => by
    obtain ⟨a, b, c⟩ := ts_lt L τ hτ
    rw [hS] at a
    rw [hV] at b c
    exact ⟨a, b, c⟩
  refine iL_ext (m + 1) _ _ _ _ (fun t ht ut => ?_)
  show evC SU2.N (Fk (m + 1) (m + m + 3 + m) N g (Ps L σ) (Ts L)) (t ++ (x ++ (y ++ []))) =
    evC SU2.N (Fk (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m)) (t ++ (rn (cN L m hV) (cB L m hV) x ++ (rn (cN L m hV) (cB L m hV) y ++ [])))
  rw [apnil, apnil, act_val (m + 1) (m + m + 3 + m) N g (Ps L σ) (Ts L) hP hT t x y ht hx hy ut ux uy,
    act_val (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m) (pn_lt L m hV) (tn_lt L m hV) t _ _ ht (rn_len _ _ x) (rn_len _ _ y) ut (rn_uc _ _ x hx ux) (rn_uc _ _ y hy uy)]
  have p : ∀ c : Cf, c.length = m + m + 3 + m → ss (tm g (lq c)) (Ps L σ) = ss (tm g (lq (rn (cN L m hV) (cB L m hV) c))) (Pn L m) := fun c hc =>
    two L (tm g (lq c)) (tm g (lq (rn (cN L m hV) (cB L m hV) c))) (fun z p => pq L σ z p) _ pl3 (fun z hz p hp => by
      have b : p.1 < 3 ∧ p.2 < 3 := pl3_all (fun p => p.1 < 3 ∧ p.2 < 3) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ p hp
      show ratR.mul (ratR.mul g (σ z p)) (re4 (lq c (li L z p.1)) (lq c (li L (up3 L z p.1) p.2)) (lq c (li L (up3 L z p.2) p.1)) (lq c (li L z p.2))) = _
      rw [h1, lqr L m hV c hc z hz _ b.1, lqr L m hV c hc _ (up3_in L z hz _) _ b.2, lqr L m hV c hc _ (up3_in L z hz _) _ b.1, lqr L m hV c hc z hz _ b.2]
      rfl)
  have q : ss (ta g t x y) (Ts L) = ss (ta g t (rn (cN L m hV) (cB L m hV) x) (rn (cN L m hV) (cB L m hV) y)) (Tn L m) :=
    two L (ta g t x y) (ta g t (rn (cN L m hV) (cB L m hV) x) (rn (cN L m hV) (cB L m hV) y)) (fun z μ => (li L z μ, si L z, si L (up3 L z μ))) _ (rg 3) (fun z hz μ hμ => by
      show ratR.mul (ratR.mul g (ratR.add ratR.one ratR.one)) (re4 (lq x (li L z μ)) (lq t (si L (up3 L z μ))) (lq y (li L z μ)) (lq t (si L z))) = _
      rw [lqr L m hV x hx z hz μ (rg_lt _ _ hμ), lqr L m hV y hy z hz μ (rg_lt _ _ hμ)]
      rfl)
  rw [p x hx, p y hy, q]

include hV in
/-- **the traces of the powers** -/
theorem re_tr (σ : Tr → Nat × Nat → Q) (h1 : ∀ z p, σ z p = ratR.one) (N : Nat) (g : Q) (j : Nat) :
    tr (L.1 * L.2.1 * L.2.2 * 3) (kp (L.1 * L.2.1 * L.2.2 * 3) (kerB L N g σ) j) =
      tr (m + m + 3 + m) (kp (m + m + 3 + m) (ker (m + 1) (m + m + 3 + m) N g (Pn L m) (Tn L m)) j) :=
  (cast L σ N g j (m + 1) (m + m + 3 + m) hV (dim L m hV)).trans (ren_tr (cN L m hV) (cB L m hV) _ _ (rel L m hV σ h1 N g) j)
end

end NuCode

#print axioms NuCode.nu_un
#print axioms NuCode.lqr
#print axioms NuCode.rel
#print axioms NuCode.re_tr
