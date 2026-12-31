/-
  lib/InertA.lean — T46 shared library (G2441, for agent1 T48 (coefficients of the CM form at inert primes)):
  for an inert prime q (lib/FactorStrict.Inert) in O = ℤ[θ], K = k + 2:
    no_norm_q     no element has norm q
    a_inert       a(q) = 0
    norm_qq       N(β) = q² ⇒ β = ±(q, 0)
    single_list   a duplicate-free list with the single member s is [s]
    a_inert_sq    q ≠ d: a(q²) = s, where s is the unique normalized one of ±(q, 0)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASum
import lib.EuclidO

namespace LibInertA
open LibInt LibGcd LibNormPiA LibNormCS LibPowCover LibResNorm LibSignTable LibNormalize LibNrmDec
  LibNormList LibNormSplit LibASum LibFactorO LibFactorStrict LibEuclidO LibSqrtOfRep

theorem split_q (K : Int) (q : Nat) (hI : Inert K q) (x y : Int) (c : Int) (h : N K x y = (q : Int) * c) :
    ∃ a b : Int, x = (q : Int) * a ∧ y = (q : Int) * b ∧ N K x y = ((q : Int) * (q : Int)) * N K a b := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hI x y ⟨c, h⟩
  exact ⟨a, b, ha, hb, by rw [ha, hb]; exact norm_scal K q a b⟩

/-- **No element has inert prime norm.** -/
theorem no_norm_q (k : Nat) (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (x y : Int)
    (h : N ((k + 2 : Nat) : Int) x y = (q : Int)) : False := by
  obtain ⟨a, b, _, _, e⟩ := split_q _ q hI x y 1 (by rw [h]; lib_int)
  obtain ⟨m, hm⟩ := nonneg_N k a b
  rw [hm, h] at e
  apply no_sq_dvd h1 m
  apply Int.ofNat.inj
  show (q : Int) * ((q : Int) * (m : Int)) = (q : Int)
  rw [show (q : Int) * ((q : Int) * (m : Int)) = (q : Int) * (q : Int) * (m : Int) by lib_int]
  exact e.symm

theorem nil_of_empty {α : Type} : ∀ L : List α, (∀ g, g ∈ L → False) → L = []
  | [], _ => rfl
  | a :: _, h => absurd (List.Mem.head _) (h a)

/-- **a(q) = 0.** -/
theorem a_inert (k e : Nat) (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) : aS k e q = (0, 0) := by
  have : nrmL k e q = [] := nil_of_empty _ (fun g hg => by
    obtain ⟨x, y⟩ := g
    exact no_norm_q k q h1 hI x y ((nrmL_iff k e q (x, y)).1 hg).1)
  show sumL (nrmL k e q) = _
  rw [this]; rfl

/-- **N(β) = q² ⇒ β = ±(q, 0).** -/
theorem norm_qq (k : Nat) (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q) (x y : Int)
    (h : N ((k + 2 : Nat) : Int) x y = ((q * q : Nat) : Int)) :
    ((x, y) : Int × Int) = ((q : Int), 0) ∨ ((x, y) : Int × Int) = neg ((q : Int), 0) := by
  obtain ⟨a, b, ha, hb, e⟩ := split_q _ q hI x y (q : Int) (by rw [h]; rfl)
  obtain ⟨m, hm⟩ := nonneg_N k a b
  rw [hm, h] at e
  have hm1 : m = 1 := by
    have e' : (q * q) * 1 = (q * q) * m := by
      apply Int.ofNat.inj
      show ((q : Int) * (q : Int)) * 1 = ((q : Int) * (q : Int)) * (m : Int)
      rw [← e]; show (q : Int) * (q : Int) * 1 = (q : Int) * (q : Int); lib_int
    have hq : 0 < q * q := Nat.mul_pos (Nat.lt_trans (Nat.succ_pos 0) h1) (Nat.lt_trans (Nat.succ_pos 0) h1)
    exact (Nat.eq_of_mul_eq_mul_left hq e').symm
  rw [hm1] at hm
  cases unit_of_norm1 k (a, b) hm with
  | inl u =>
    have ea : a = 1 := congrArg Prod.fst u
    have eb : b = 0 := congrArg Prod.snd u
    left; rw [ha, hb, ea, eb]
    exact pair_eq (by lib_int) (by lib_int)
  | inr u =>
    have ea : a = -1 := congrArg Prod.fst u
    have eb : b = 0 := congrArg Prod.snd u
    right; rw [ha, hb, ea, eb]
    show (((q : Int) * -1, (q : Int) * 0) : Int × Int) = (-(q : Int), -0)
    exact pair_eq (by lib_int) (by lib_int)

theorem single_list {α : Type} (s : α) (L : List α) (hL : ND L) (hm : ∀ g, g ∈ L ↔ g = s) : L = [s] := by
  cases L with
  | nil => exact absurd ((hm s).2 rfl) (fun h => nomatch h)
  | cons c L' =>
    cases hL with
    | cons hc _ =>
      have ec : c = s := (hm c).1 (List.Mem.head L')
      cases L' with
      | nil => rw [ec]
      | cons w L'' =>
        exfalso
        have ew : w = s := (hm w).1 (List.Mem.tail c (List.Mem.head L''))
        exact hc (by rw [ec, ← ew]; exact List.Mem.head L'')

theorem norm_q0 (K q : Int) : N K q 0 = q * q := by unfold N; lib_int

/-- **a(q²) = the normalized one of ±(q, 0).** -/
theorem a_inert_sq (k e : Nat) (h1d : 1 < e + 1) (hp : primeT (e + 1) = true) (hn : negT (e + 1) = true)
    (hpm : pmT (e + 1) = true) (q : Nat) (h1 : 1 < q) (hI : Inert ((k + 2 : Nat) : Int) q)
    (hqd : ¬ IDv ((e + 1 : Nat) : Int) (q : Int)) :
    ∃ s : Int × Int, (s = ((q : Int), 0) ∨ s = neg ((q : Int), 0)) ∧ Nrm (e + 1) ((k + 2 : Nat) : Int) s ∧
      aS k e (q * q) = s := by
  have hr : ¬ IDv ((e + 1 : Nat) : Int) (rho ((k + 2 : Nat) : Int) ((q : Int), 0)) := by
    have : rho ((k + 2 : Nat) : Int) ((q : Int), 0) = (q : Int) := by
      show (q : Int) + 2 * ((k + 2 : Nat) : Int) * 0 = (q : Int); lib_int
    rw [this]; exact hqd
  obtain ⟨hor, hnot⟩ := nrm_one_of e h1d hp hn hpm _ ((q : Int), 0) hr
  have hnq : Nm ((k + 2 : Nat) : Int) ((q : Int), 0) = ((q * q : Nat) : Int) := norm_q0 _ (q : Int)
  have hnq' : Nm ((k + 2 : Nat) : Int) (neg ((q : Int), 0)) = ((q * q : Nat) : Int) := by
    show N _ (-(q : Int)) (-0) = _; unfold N; show _ = (q : Int) * (q : Int); lib_int
  have key : ∀ s : Int × Int, (s = ((q : Int), 0) ∨ s = neg ((q : Int), 0)) → Nrm (e + 1) ((k + 2 : Nat) : Int) s →
      aS k e (q * q) = s := fun s hs hN => by
    have hm : ∀ g, g ∈ nrmL k e (q * q) ↔ g = s := fun g => by
      refine (nrmL_iff k e (q * q) g).trans ⟨fun ⟨hg1, hg2⟩ => ?_, fun eg => ?_⟩
      · obtain ⟨x, y⟩ := g
        cases norm_qq k q h1 hI x y hg1 with
        | inl e1 =>
          cases hs with
          | inl es => rw [e1, es]
          | inr es => rw [e1] at hg2; rw [es] at hN; exact absurd ⟨hg2, hN⟩ hnot
        | inr e2 =>
          cases hs with
          | inl es => rw [e2] at hg2; rw [es] at hN; exact absurd ⟨hN, hg2⟩ hnot
          | inr es => rw [e2, es]
      · rw [eg]
        cases hs with
        | inl es => rw [es]; exact ⟨hnq, es ▸ hN⟩
        | inr es => rw [es]; exact ⟨hnq', es ▸ hN⟩
    show sumL (nrmL k e (q * q)) = s
    rw [single_list s _ (nd_nrmL k e (q * q)) hm]
    obtain ⟨s1, s2⟩ := s
    show ((s1 + 0, s2 + 0) : Int × Int) = (s1, s2)
    exact pair_eq (by lib_int) (by lib_int)
  cases hor with
  | inl h => exact ⟨_, Or.inl rfl, h, key _ (Or.inl rfl) h⟩
  | inr h => exact ⟨_, Or.inr rfl, h, key _ (Or.inr rfl) h⟩

end LibInertA

#print axioms LibInertA.no_norm_q
#print axioms LibInertA.a_inert
#print axioms LibInertA.norm_qq
#print axioms LibInertA.single_list
#print axioms LibInertA.a_inert_sq

#print axioms LibInertA.split_q
#print axioms LibInertA.nil_of_empty
#print axioms LibInertA.norm_q0
