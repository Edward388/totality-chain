/-
  lang/UnitCirc3 — T49 (O3') (iii), step 3: **an integer vector with Σ a_i² = 1 + t, (Σ a_i)² = 1 + ℓt (ℓ terms,
  ℓ prime) is constant plus a signed unit vector** — the coefficient form of "u·ū = 1 ⇒ u = ±ζ^k" in ℤ[C_ℓ]/(N).
    mul_cancel    L·x = L·y, L = ℓ ≠ 0 ⇒ x = y                   (LibInt.int_noZD)
    sq_shift      Σ (a_i − u)² = Σ a_i² − 2u Σ a_i + n u²
    sm_shift      Σ (a_i − u) = Σ a_i − n u
    s_pm          s² = 1 + ℓt ⇒ s = 1 + ℓu or s = −1 + ℓu     (FermatUnique.int_euclid)
    unit_vec      ⇒ ∃ u ε, ε = ±1, Σ (a_i − u) = ε and (a_i − u) is a signed unit vector (UnitCirc2.OneHot)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.UnitCirc2
import lang.FermatUnique

namespace UnitCirc3

open UnitCirc1 UnitCirc2

theorem mul_cancel (p : Nat) (x y : Int) (h : Int.ofNat (p + 1 + 1) * x = Int.ofNat (p + 1 + 1) * y) : x = y := by
  have h0 : LibInt.intR.mul (Int.ofNat (p + 1 + 1)) (x - y) = LibInt.intR.zero := by
    show Int.ofNat (p + 1 + 1) * (x - y) = 0
    calc Int.ofNat (p + 1 + 1) * (x - y) = Int.ofNat (p + 1 + 1) * x - Int.ofNat (p + 1 + 1) * y := by lib_int
      _ = Int.ofNat (p + 1 + 1) * y - Int.ofNat (p + 1 + 1) * y := by rw [h]
      _ = 0 := by lib_int
  cases LibInt.int_noZD _ _ h0 with
  | inl hL => exact Nat.noConfusion (Int.ofNat.inj hL)
  | inr hd =>
    have hd' : x - y = 0 := hd
    calc x = (x - y) + y := by lib_int
      _ = 0 + y := by rw [hd']
      _ = y := by lib_int

theorem sq_shift (u : Int) : ∀ l, sq (l.map (fun a => a - u)) = sq l - 2 * u * sm l + ln l * u * u
  | [] => by show (0 : Int) = 0 - 2 * u * 0 + 0 * u * u; lib_int
  | x :: xs => by
    show (x - u) * (x - u) + sq (xs.map (fun a => a - u)) = (x * x + sq xs) - 2 * u * (x + sm xs) + (1 + ln xs) * u * u
    rw [sq_shift u xs]; lib_int

theorem sm_shift (u : Int) : ∀ l, sm (l.map (fun a => a - u)) = sm l - ln l * u
  | [] => by show (0 : Int) = 0 - 0 * u; lib_int
  | x :: xs => by
    show (x - u) + sm (xs.map (fun a => a - u)) = (x + sm xs) - (1 + ln xs) * u
    rw [sm_shift u xs]; lib_int

/-- **s² = 1 + ℓt ⇒ s ≡ ±1 (mod ℓ)**. -/
theorem s_pm (p : Nat) (hp : ∀ d, FTAChain.Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (s t : Int)
    (h : s * s = 1 + Int.ofNat (p + 1 + 1) * t) :
    (∃ u, s = 1 + Int.ofNat (p + 1 + 1) * u) ∨ (∃ u, s = -1 + Int.ofNat (p + 1 + 1) * u) := by
  have h2 : (s - 1) * (s + 1) = Int.ofNat (p + 1 + 1) * t := by
    calc (s - 1) * (s + 1) = s * s - 1 := by lib_int
      _ = (1 + Int.ofNat (p + 1 + 1) * t) - 1 := by rw [h]
      _ = Int.ofNat (p + 1 + 1) * t := by lib_int
  cases FermatUnique.int_euclid p hp (s - 1) (s + 1) t h2 with
  | inl h' =>
    obtain ⟨u, hu⟩ := h'
    exact Or.inl ⟨u, by calc s = (s - 1) + 1 := by lib_int
      _ = Int.ofNat (p + 1 + 1) * u + 1 := by rw [hu]
      _ = 1 + Int.ofNat (p + 1 + 1) * u := by lib_int⟩
  | inr h' =>
    obtain ⟨u, hu⟩ := h'
    exact Or.inr ⟨u, by calc s = (s + 1) - 1 := by lib_int
      _ = Int.ofNat (p + 1 + 1) * u - 1 := by rw [hu]
      _ = -1 + Int.ofNat (p + 1 + 1) * u := by lib_int⟩

/-- the shifted vector for s = ε + ℓu: Σ c = ε and Σ c² = 1. -/
theorem shift_sums (p : Nat) (l : List Int) (t u ε : Int) (hε : ε * ε = 1)
    (hn : ln l = Int.ofNat (p + 1 + 1)) (hq : sq l = 1 + t)
    (hs2 : sm l * sm l = 1 + Int.ofNat (p + 1 + 1) * t) (hs : sm l = ε + Int.ofNat (p + 1 + 1) * u) :
    sm (l.map (fun a => a - u)) = ε ∧ sq (l.map (fun a => a - u)) = 1 := by
  refine ⟨by rw [sm_shift, hn, hs]; lib_int, ?_⟩
  have ht : t = 2 * ε * u + Int.ofNat (p + 1 + 1) * u * u := by
    apply mul_cancel p
    have e1 : Int.ofNat (p + 1 + 1) * t = sm l * sm l - 1 := by rw [hs2]; lib_int
    rw [e1, hs]
    calc (ε + Int.ofNat (p + 1 + 1) * u) * (ε + Int.ofNat (p + 1 + 1) * u) - 1
        = ε * ε - 1 + Int.ofNat (p + 1 + 1) * (2 * ε * u + Int.ofNat (p + 1 + 1) * u * u) := by lib_int
      _ = 1 - 1 + Int.ofNat (p + 1 + 1) * (2 * ε * u + Int.ofNat (p + 1 + 1) * u * u) := by rw [hε]
      _ = Int.ofNat (p + 1 + 1) * (2 * ε * u + Int.ofNat (p + 1 + 1) * u * u) := by lib_int
  rw [sq_shift, hq, hn, hs, ht]
  calc 1 + (2 * ε * u + Int.ofNat (p + 1 + 1) * u * u) - 2 * u * (ε + Int.ofNat (p + 1 + 1) * u)
        + Int.ofNat (p + 1 + 1) * u * u = 1 := by lib_int

/-- **u·ū = 1 in coefficient form ⇒ constant + signed unit vector**: Σ a_i² = 1 + t, (Σ a_i)² = 1 + ℓt, ℓ terms ⇒
  for some u and ε = ±1, the vector (a_i − u) has sum ε and is ±(unit vector). -/
theorem unit_vec (p : Nat) (hp : ∀ d, FTAChain.Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (l : List Int) (t : Int)
    (hn : ln l = Int.ofNat (p + 1 + 1)) (hq : sq l = 1 + t) (hs2 : sm l * sm l = 1 + Int.ofNat (p + 1 + 1) * t) :
    ∃ u ε, (ε = 1 ∨ ε = -1) ∧ sm (l.map (fun a => a - u)) = ε ∧ OneHot (l.map (fun a => a - u)) := by
  cases s_pm p hp (sm l) t hs2 with
  | inl h =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨h1, h2⟩ := shift_sums p l t u 1 rfl hn hq hs2 hu
    exact ⟨u, 1, Or.inl rfl, h1, one_hot _ h2⟩
  | inr h =>
    obtain ⟨u, hu⟩ := h
    obtain ⟨h1, h2⟩ := shift_sums p l t u (-1) rfl hn hq hs2 hu
    exact ⟨u, -1, Or.inr rfl, h1, one_hot _ h2⟩

end UnitCirc3

#print axioms UnitCirc3.mul_cancel
#print axioms UnitCirc3.sq_shift
#print axioms UnitCirc3.sm_shift
#print axioms UnitCirc3.s_pm
#print axioms UnitCirc3.shift_sums
#print axioms UnitCirc3.unit_vec
