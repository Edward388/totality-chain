/-
  hodge/CosetDev.lean — T41 cycle 1930 (goal G862c, step 3a): the coset-averaged balance condition as a sum of
  per-element deviations in Int. For ρ + 14j₀ = p·y (j₀ < p) and S = Σ_{i<p} i:
    dev_unit   gcd(c, p) = 1:  omitR(c) = 14S + p·(⟨ρc⟩_14 − ⟨yc⟩_14)
    dev_div    c = p·e:        omitR(c) = 14S + p·((p − 1)(⟨ρe⟩_14 − 7))
    part_zero  L balanced at 14p (coset units of CosetBal) and omitR(x) = 14S + p·f(x) on L  ⇒  Σ_{x∈L} f(x) = 0
  int_cancel: k > 0, k·z = 0 ⇒ z = 0 (hand proof on the constructors of Int).

  Lean 4 core plus hodge/CosetBal, lib/IntRing (lib_int); no axioms.
-/
import hodge.CosetBal
import lib.IntRing

namespace CosetDev
open GcdHand ModHand OrbitSum APPairGen PermSum FamMod FamArith Indecomp FamIndec3 FamBal CosetAvg CosetUnit CosetBal QFamPrime

theorem int_cancel (k : Nat) (z : Int) (hk : 0 < k) (h : (k : Int) * z = 0) : z = 0 := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k =>
    cases z with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        have h' : Int.ofNat ((k + 1) * (n + 1)) = Int.ofNat 0 := h
        have h'' : (k + 1) * (n + 1) = 0 := Int.ofNat.inj h'
        rw [show (k + 1) * (n + 1) = ((k + 1) * n + k) + 1 by lib_nat] at h''
        exact Nat.noConfusion h''
    | negSucc n =>
      have h' : Int.negOfNat ((k + 1) * (n + 1)) = Int.ofNat 0 := h
      rw [show (k + 1) * (n + 1) = ((k + 1) * n + k) + 1 by lib_nat] at h'
      exact Int.noConfusion h'

/-- Int-valued list sum -/
def gsI (f : Nat → Int) : List Nat → Int
  | [] => 0
  | x :: l => f x + gsI f l

theorem gs_cast (g : Nat → Nat) : ∀ L : List Nat, ((gs g L : Nat) : Int) = gsI (fun x => (g x : Int)) L
  | [] => rfl
  | x :: L => by
    show Int.ofNat (g x + gs g L) = (g x : Int) + gsI (fun x => (g x : Int)) L
    rw [← gs_cast g L]; rfl

theorem gsI_affine (g : Nat → Int) (f : Nat → Int) (a b : Int) :
    ∀ L : List Nat, (∀ x, x ∈ L → g x = a + b * f x) → gsI g L = (L.length : Int) * a + b * gsI f L
  | [], _ => by show (0 : Int) = 0 * a + b * 0; lib_int
  | x :: L, h => by
    show g x + gsI g L = (((L.length + 1 : Nat)) : Int) * a + b * (f x + gsI f L)
    rw [h x (List.Mem.head _), gsI_affine g f a b L (fun y hy => h y (List.Mem.tail _ hy))]
    show a + b * f x + ((L.length : Int) * a + b * gsI f L) = ((L.length : Int) + 1) * a + b * (f x + gsI f L)
    lib_int

theorem sumS (p : Nat) : ((sumF (fun i => i) p : Nat) : Int) + (sumF (fun i => i) p : Nat) + (p : Int) = (p : Int) * p := by
  have h := congrArg Int.ofNat (sum_id p)
  exact h

theorem dev_unit (p ρ j0 y c : Nat) (hi : j0 < p) (ht : ρ + 14 * j0 = p * y) (hx : Nat.gcd c p = 1) :
    (omitR p ρ j0 c : Int) = 14 * (sumF (fun i => i) p : Nat) + (p : Int) * (((ρ * c) % 14 : Nat) - ((y * c) % 14 : Nat)) := by
  have h := congrArg Int.ofNat (coset_omit p ρ j0 y c hi ht hx)
  have h' : (omitR p ρ j0 c : Int) + (p : Int) * ((y * c) % 14 : Nat)
      = (p : Int) * ((ρ * c) % 14 : Nat) + 14 * (sumF (fun i => i) p : Nat) := h
  generalize (omitR p ρ j0 c : Int) = O at h' ⊢
  generalize (((y * c) % 14 : Nat) : Int) = Y at h' ⊢
  generalize (((ρ * c) % 14 : Nat) : Int) = R at h' ⊢
  generalize ((sumF (fun i => i) p : Nat) : Int) = S at h' ⊢
  calc O = (O + p * Y) - p * Y := by lib_int
    _ = (p * R + 14 * S) - p * Y := by rw [h']
    _ = _ := by lib_int

theorem dev_div (p ρ j0 e : Nat) (hi : j0 < p) :
    (omitR p ρ j0 (p * e) : Int) = 14 * (sumF (fun i => i) p : Nat) + (p : Int) * (((p : Int) - 1) * (((ρ * e) % 14 : Nat) - 7)) := by
  have h := congrArg Int.ofNat (coset_omit_div p ρ j0 e hi)
  have h' : (omitR p ρ j0 (p * e) : Int) + (p : Int) * ((ρ * e) % 14 : Nat)
      = (p : Int) * ((p : Int) * ((ρ * e) % 14 : Nat)) := h
  have hS := sumS p
  generalize (omitR p ρ j0 (p * e) : Int) = O at h' ⊢
  generalize (((ρ * e) % 14 : Nat) : Int) = R at h' ⊢
  generalize ((sumF (fun i => i) p : Nat) : Int) = S at hS ⊢
  calc O = (O + p * R) - p * R := by lib_int
    _ = p * (p * R) - p * R := by rw [h']
    _ = 14 * S + p * ((p - 1) * (R - 7)) - 7 * ((S + S + p) - p * p) := by lib_int
    _ = 14 * S + p * ((p - 1) * (R - 7)) - 7 * ((p * p) - p * p) := by rw [hS]
    _ = _ := by lib_int

/-- **Coset-averaged balance as a sum of deviations.** -/
theorem part_zero (p ρ j0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hρ14 : Nat.gcd ρ 14 = 1) (hρ : ρ < 14) (hj : j0 < p) (h0 : p ∣ ρ + 14 * j0) (L : List Nat)
    (hb : bal (14 * p) L = true) (f : Nat → Int)
    (hf : ∀ x, x ∈ L → (omitR p ρ j0 x : Int) = 14 * (sumF (fun i => i) p : Nat) + (p : Int) * f x) :
    gsI f L = 0 := by
  have h := congrArg Int.ofNat (coset_bal p ρ j0 hp hpr h14 hρ14 hρ hj h0 L hb)
  have h' : ((gs (fun x => omitR p ρ j0 x) L : Nat) : Int) + ((gs (fun x => omitR p ρ j0 x) L : Nat) : Int)
      + (L.length : Int) * (14 * p) = (p : Int) * ((L.length : Int) * (14 * p)) := h
  rw [gs_cast, gsI_affine _ f (14 * (sumF (fun i => i) p : Nat)) (p : Int) L hf] at h'
  have hS := sumS p
  apply int_cancel (2 * p) _ (Nat.mul_pos (Nat.succ_pos 1) hp)
  generalize gsI f L = F at h' ⊢
  generalize ((sumF (fun i => i) p : Nat) : Int) = S at h' hS
  generalize (L.length : Int) = n at h'
  show (2 : Int) * p * F = 0
  calc (2 : Int) * p * F
      = ((n * (14 * S) + p * F) + (n * (14 * S) + p * F) + n * (14 * p)) - 14 * n * (S + S + p) := by lib_int
    _ = p * (n * (14 * p)) - 14 * n * (S + S + p) := by rw [h']
    _ = p * (n * (14 * p)) - 14 * n * (p * p) := by rw [hS]
    _ = 0 := by lib_int

end CosetDev

#print axioms CosetDev.int_cancel
#print axioms CosetDev.gs_cast
#print axioms CosetDev.gsI_affine
#print axioms CosetDev.sumS
#print axioms CosetDev.dev_unit
#print axioms CosetDev.dev_div
#print axioms CosetDev.part_zero
