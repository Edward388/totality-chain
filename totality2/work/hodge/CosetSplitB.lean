/-
  hodge/CosetSplitB.lean — T41 cycle 1932 (goal G862c, step 3e, part B): on a part c :: A of a completed split of
  Fq = 7p :: F_p (p = 14a + v), balanced at 14p, the coset ρ condition reads
      W·D_ρ + f_ρ(c) = 0,   W = n₁ − δ(p − 1),  D_ρ = ρ − ⟨ρx₀⟩_14,
  where omitR(c) = 14S + p·f_ρ(c) (CosetDev) and n₁, δ are the counts of ordinary and special elements of A
  (CosetSplitA). Lean 4 core plus hodge/CosetWeight, hodge/CosetSplitA; no axioms.
-/
import hodge.CosetWeight
import hodge.CosetSplitA

namespace CosetSplitB
open GcdHand ModHand OrbitSum PermSum FamMod FamArith Indecomp FamIndec2 FamIndec3 FamBal QFamPrime CosetAvg CosetBal
  CosetDev CosetWeight CosetSplitA

/-- part_zero with the sum of omitR given directly -/
theorem part_zero' (p ρ j0 : Nat) (hp : 0 < p) (hpr : ∀ d, d ∣ p → d = 1 ∨ d = p) (h14 : Nat.gcd 14 p = 1)
    (hρ14 : Nat.gcd ρ 14 = 1) (hρ : ρ < 14) (hj : j0 < p) (h0 : p ∣ ρ + 14 * j0) (L : List Nat)
    (hb : bal (14 * p) L = true) (T : Int)
    (hT : gsI (fun x => (omitR p ρ j0 x : Int)) L = (L.length : Int) * (14 * (sumF (fun i => i) p : Nat)) + (p : Int) * T) :
    T = 0 := by
  have h := congrArg Int.ofNat (coset_bal p ρ j0 hp hpr h14 hρ14 hρ hj h0 L hb)
  have h' : ((gs (fun x => omitR p ρ j0 x) L : Nat) : Int) + ((gs (fun x => omitR p ρ j0 x) L : Nat) : Int)
      + (L.length : Int) * (14 * p) = (p : Int) * ((L.length : Int) * (14 * p)) := h
  rw [gs_cast, hT] at h'
  have hS := sumS p
  apply int_cancel (2 * p) _ (Nat.mul_pos (Nat.succ_pos 1) hp)
  generalize ((sumF (fun i => i) p : Nat) : Int) = S at h' hS
  generalize (L.length : Int) = n at h'
  show (2 : Int) * p * T = 0
  calc (2 : Int) * p * T
      = ((n * (14 * S) + p * T) + (n * (14 * S) + p * T) + n * (14 * p)) - 14 * n * (S + S + p) := by lib_int
    _ = p * (n * (14 * p)) - 14 * n * (S + S + p) := by rw [h']
    _ = p * (n * (14 * p)) - 14 * n * (p * p) := by rw [hS]
    _ = 0 := by lib_int

/-- the coset weight of an element: 1 (ordinary), −(p − 1) (special), 0 (7p) -/
def wI (p i0 x : Nat) : Int := (io p i0 x : Int) - (isp p i0 x : Int) * ((p : Int) - 1)

theorem gsI_wI (p i0 : Nat) : ∀ A : List Nat,
    gsI (wI p i0) A = (gs (io p i0) A : Int) - (gs (isp p i0) A : Int) * ((p : Int) - 1)
  | [] => by show (0 : Int) = ((0 : Nat) : Int) - ((0 : Nat) : Int) * _; show (0 : Int) = 0 - 0 * _; lib_int
  | x :: A => by
    show wI p i0 x + gsI (wI p i0) A = ((io p i0 x + gs (io p i0) A : Nat) : Int)
      - ((isp p i0 x + gs (isp p i0) A : Nat) : Int) * ((p : Int) - 1)
    rw [gsI_wI p i0 A]
    show (io p i0 x : Int) - (isp p i0 x : Int) * ((p : Int) - 1)
        + ((gs (io p i0) A : Int) - (gs (isp p i0) A : Int) * ((p : Int) - 1))
      = ((io p i0 x : Int) + (gs (io p i0) A : Int)) - ((isp p i0 x : Int) + (gs (isp p i0) A : Int)) * ((p : Int) - 1)
    lib_int

/-- every element of Fq has omitR = 14S + p·(w·D_ρ) -/
theorem elem_dev (a v i0 x0 ρ j0 y : Nat) (hv : v = 3 ∨ v = 5) (hpr : ∀ d, d ∣ (14 * a + v) → d = 1 ∨ d = 14 * a + v)
    (h14 : Nat.gcd 14 (14 * a + v) = 1) (hi : i0 < 14 * a + v) (hx : 1 + 14 * i0 = (14 * a + v) * x0)
    (hρ : ρ < 14) (hj : j0 < 14 * a + v) (ht : ρ + 14 * j0 = (14 * a + v) * y)
    (hT : (((ρ * (x0 + 6)) % 14 : Nat) : Int) - 7 = (((ρ * x0) % 14 : Nat) : Int) - ρ) (hT7 : (ρ * 7) % 14 = 7)
    (x : Nat) (hxF : x ∈ Fq (14 * a + v) i0) :
    (omitR (14 * a + v) ρ j0 x : Int) = 14 * (sumF (fun i => i) (14 * a + v) : Nat)
      + ((14 * a + v : Nat) : Int) * (wI (14 * a + v) i0 x * ((ρ : Int) - ((ρ * x0) % 14 : Nat))) := by
  have hp : 0 < 14 * a + v := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have h0 : (14 * a + v) ∣ 1 + 14 * i0 := ⟨x0, hx⟩
  have hx' : x ∈ 7 * (14 * a + v) :: fam (14 * a + v) i0 := hxF
  cases hx' with
  | head =>
    have ⟨e1, e2, _⟩ := kind_half a v i0
    unfold wI; rw [e1, e2, show 7 * (14 * a + v) = (14 * a + v) * 7 by lib_nat, f_half _ ρ j0 hj hT7]
    show _ = _ + ((14 * a + v : Nat) : Int) * ((((0 : Nat) : Int) - ((0 : Nat) : Int) * _) * _)
    show _ = _ + ((14 * a + v : Nat) : Int) * (((0 : Int) - 0 * _) * _)
    lib_int
  | tail _ hf =>
    rcases fam_kind _ i0 x hf with e | ⟨k, hk, hk0, e⟩
    · subst e
      have ⟨e1, e2, _⟩ := kind_sst a v i0 hv
      unfold wI; rw [e1, e2]
      rw [show sst (14 * a + v) i0 = (14 * a + v) * (x0 + 6) by unfold sst; rw [show 1 + 14 * i0 + 6 * (14 * a + v) = (1 + 14 * i0) + 6 * (14 * a + v) by lib_nat, hx]; lib_nat]
      rw [f_spec _ ρ j0 x0 hj hT]
      show _ = _ + ((14 * a + v : Nat) : Int) * (((0 : Int) - 1 * _) * _)
      lib_int
    · subst e
      have ⟨e1, e2, _⟩ := kind_ord a v i0 k hv
      unfold wI; rw [e1, e2]
      rw [f_ord _ ρ j0 y i0 x0 k hρ hj ht hx (cop_coset _ k i0 hp hpr h14 hk hi h0 hk0)]
      show _ = _ + ((14 * a + v : Nat) : Int) * (((1 : Int) - 0 * _) * _)
      lib_int

/-- **The coset ρ condition of a part c :: A.** -/
theorem part_eq (a v i0 x0 ρ j0 y : Nat) (hv : v = 3 ∨ v = 5) (hpr : ∀ d, d ∣ (14 * a + v) → d = 1 ∨ d = 14 * a + v)
    (h14 : Nat.gcd 14 (14 * a + v) = 1) (hi : i0 < 14 * a + v) (hx : 1 + 14 * i0 = (14 * a + v) * x0)
    (hρ14 : Nat.gcd ρ 14 = 1) (hρ : ρ < 14) (hj : j0 < 14 * a + v) (ht : ρ + 14 * j0 = (14 * a + v) * y)
    (hT : (((ρ * (x0 + 6)) % 14 : Nat) : Int) - 7 = (((ρ * x0) % 14 : Nat) : Int) - ρ) (hT7 : (ρ * 7) % 14 = 7)
    (A : List Nat) (hA : ∀ x, x ∈ A → x ∈ Fq (14 * a + v) i0) (c : Nat) (fc : Int)
    (hc : (omitR (14 * a + v) ρ j0 c : Int) = 14 * (sumF (fun i => i) (14 * a + v) : Nat) + ((14 * a + v : Nat) : Int) * fc)
    (hb : bal (14 * (14 * a + v)) (c :: A) = true) :
    ((gs (io (14 * a + v) i0) A : Int) - (gs (isp (14 * a + v) i0) A : Int) * (((14 * a + v : Nat) : Int) - 1))
      * ((ρ : Int) - ((ρ * x0) % 14 : Nat)) + fc = 0 := by
  have hp : 0 < 14 * a + v := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have h0j : (14 * a + v) ∣ ρ + 14 * j0 := ⟨y, ht⟩
  have hsumA := gsI_affine (fun x => (omitR (14 * a + v) ρ j0 x : Int))
    (fun x => wI (14 * a + v) i0 x * ((ρ : Int) - ((ρ * x0) % 14 : Nat)))
    (14 * (sumF (fun i => i) (14 * a + v) : Nat)) ((14 * a + v : Nat) : Int) A
    (fun x hxA => elem_dev a v i0 x0 ρ j0 y hv hpr h14 hi hx hρ hj ht hT hT7 x (hA x hxA))
  have hW := gsI_affine (fun x => wI (14 * a + v) i0 x * ((ρ : Int) - ((ρ * x0) % 14 : Nat)))
    (wI (14 * a + v) i0) 0 ((ρ : Int) - ((ρ * x0) % 14 : Nat)) A (fun x _ => by lib_int)
  rw [gsI_wI] at hW
  have key := part_zero' (14 * a + v) ρ j0 hp hpr h14 hρ14 hρ hj h0j (c :: A) hb
    (fc + ((gs (io (14 * a + v) i0) A : Int) - (gs (isp (14 * a + v) i0) A : Int) * (((14 * a + v : Nat) : Int) - 1))
      * ((ρ : Int) - ((ρ * x0) % 14 : Nat)))
    (by
      show (omitR (14 * a + v) ρ j0 c : Int) + gsI (fun x => (omitR (14 * a + v) ρ j0 x : Int)) A = _
      rw [hc, hsumA, hW]
      show _ = ((A.length + 1 : Nat) : Int) * _ + _
      show _ = ((A.length : Int) + 1) * _ + _
      lib_int)
  calc _ = fc + ((gs (io (14 * a + v) i0) A : Int) - (gs (isp (14 * a + v) i0) A : Int) * (((14 * a + v : Nat) : Int) - 1))
      * ((ρ : Int) - ((ρ * x0) % 14 : Nat)) := by lib_int
    _ = 0 := key

end CosetSplitB

#print axioms CosetSplitB.part_zero'
#print axioms CosetSplitB.gsI_wI
#print axioms CosetSplitB.elem_dev
#print axioms CosetSplitB.part_eq
