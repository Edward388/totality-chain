/-
  lib/BernBridge.lean — T46 shared library: a bridge between the integer Bernstein checker with bisection
  (lib/BernCheck, lib/BernSub: kernel Int/Nat arithmetic, fast) and the coefficient-list polynomials of
  lib/PolyShift, plus covers of integer intervals by unit cells.
    pev_ev        BernCheck.pev a x = PolyShift.ev (map castZ a) x
    sub_pm1       checks on [−1, 0] and [0, 1]  ⇒  pev a ≥ 0 on [−1, 1]
    subAll, sub_lh   checks on [L + i, L + i + 1] for i ≤ m  ⇒  pev a ≥ 0 on [L, L + m + 1]
    demo_t4       80x^4 − 80x^2 + 21 = 10 (T_4 + 1 + 1/10) ≥ 0 on [−1, 1] (bisection depth 2, rfl)
    demo_t6       3200x^6 − 4800x^4 + 1800x^2 + 1 = 100 (T_6 + 1 + 1/100) ≥ 0 on [−1, 1] (depth 4, rfl)
  (The rational checkers of lib/PolyBern* normalize through LibMod.md and stall on such coefficients.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernPos
import lib.PolyShift

namespace LibBernBridge
open DetChain YMChain LibORingBnd LibRing LibBernCheck LibBernSub

theorem i_add_zero' : ∀ L : Int, L + 0 = L
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

/-- **The two Horner evaluations agree.** -/
theorem pev_ev (x : R) : ∀ a : List Int, pev K a x = LibPolyShift.ev K (a.map (castZ K)) x
  | [] => rfl
  | c :: cs => by
    show K.add (castZ K c) (K.mul x (pev K cs x)) = K.add (castZ K c) (K.mul x (LibPolyShift.ev K (cs.map (castZ K)) x))
    rw [pev_ev x cs]

theorem cell_hyp (L : Int) (x : R) (h0 : O.le (castZ K L) x) (h1 : O.le x (K.add (castZ K L) K.one)) :
    And (O.le K.zero (K.add (K.mul (castN K (0 + 1)) x) (K.neg (castZ K L))))
      (O.le K.zero (K.add (K.add (castZ K L) (castN K 1)) (K.neg (K.mul (castN K (0 + 1)) x)))) := by
  have e1 : castN K (0 + 1) = K.add K.one K.zero := rfl
  rw [e1]
  exact ⟨le_congr K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h0 (O.le_refl (K.neg (castZ K L)))),
    le_congr K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ h1 (O.le_refl (K.neg x)))⟩

include h10 in
/-- **[−1, 1] from two unit checks.** -/
theorem sub_pm1 (a : List Int) (r k : Nat) (hm : subOK a r k (-1) 1 = true) (hp : subOK a r k 0 1 = true)
    (x : R) (h0 : O.le (K.neg K.one) x) (h1 : O.le x K.one) : O.le K.zero (pev K a x) := by
  have em : castZ K (-1) = K.neg (K.add K.one K.zero) := rfl
  have ez : castZ K 0 = K.zero := rfl
  match O.le_total x K.zero with
  | Or.inl hx =>
    have hc := cell_hyp K O (-1) x (le_congr K O (by rw [em]; lib_ring) rfl h0) (le_congr K O rfl (by rw [em]; lib_ring) hx)
    exact sub_sound K O h10 a r k (-1) 0 hm x hc.1 hc.2
  | Or.inr hx =>
    have hc := cell_hyp K O 0 x (le_congr K O (by rw [ez]) rfl hx) (le_congr K O rfl (by rw [ez]; lib_ring) h1)
    exact sub_sound K O h10 a r k 0 0 hp x hc.1 hc.2

/-- the unit checks on [L + i, L + i + 1], i ≤ m. -/
def subAll (a : List Int) (r k : Nat) (L : Int) : Nat → Bool
  | 0 => subOK a r k L 1
  | m + 1 => subAll a r k L m && subOK a r k (L + Int.ofNat (m + 1)) 1

theorem subAll_at (a : List Int) (r k : Nat) (L : Int) : ∀ m, subAll a r k L m = true → ∀ i, i ≤ m →
    subOK a r k (L + Int.ofNat i) 1 = true :=
  LibPolyCells2.all_of (fun i => subOK a r k (L + Int.ofNat i) 1) (subAll a r k L)
    (by show subOK a r k L 1 = subOK a r k (L + 0) 1; rw [show L + 0 = L from i_add_zero' L]) (fun _ => rfl)

include h10 in
/-- **Integer intervals from unit cells.** -/
theorem sub_lh (a : List Int) (r k : Nat) (L : Int) (m : Nat) (h : subAll a r k L m = true) (x : R)
    (h0 : O.le (castZ K L) x) (h1 : O.le x (castZ K (L + Int.ofNat (m + 1)))) : O.le K.zero (pev K a x) :=
  LibORingCells.cover_cells K O (fun i => castZ K (L + Int.ofNat i)) m (fun x => O.le K.zero (pev K a x))
    (fun i hi y hy0 hy1 => by
      have e : castZ K (L + Int.ofNat (i + 1)) = K.add (castZ K (L + Int.ofNat i)) K.one := by
        rw [LibCastZ.castZ_add K L, LibCastZ.castZ_add K L]
        show K.add (castZ K L) (castN K (i + 1)) = K.add (K.add (castZ K L) (castN K i)) K.one
        show K.add (castZ K L) (K.add K.one (castN K i)) = _
        lib_ring
      have hc := cell_hyp K O (L + Int.ofNat i) y hy0 (le_congr K O rfl e hy1)
      exact sub_sound K O h10 a r k (L + Int.ofNat i) 0 (subAll_at a r k L m h i hi) y hc.1 hc.2)
    x (le_congr K O (by show castZ K L = castZ K (L + 0); rw [show L + 0 = L from i_add_zero' L]) rfl h0) h1

include h10 in
/-- **10 (T_4 + 1 + 1/10) ≥ 0 on [−1, 1].** -/
theorem demo_t4 (x : R) (h0 : O.le (K.neg K.one) x) (h1 : O.le x K.one) : O.le K.zero (pev K [21, 0, -80, 0, 80] x) :=
  sub_pm1 K O h10 _ 0 2 rfl rfl x h0 h1

include h10 in
/-- **100 (T_6 + 1 + 1/100) ≥ 0 on [−1, 1].** -/
theorem demo_t6 (x : R) (h0 : O.le (K.neg K.one) x) (h1 : O.le x K.one) :
    O.le K.zero (pev K [1, 0, 1800, 0, -4800, 0, 3200] x) :=
  sub_pm1 K O h10 _ 0 4 rfl rfl x h0 h1
end

end LibBernBridge

#print axioms LibBernBridge.i_add_zero'
#print axioms LibBernBridge.pev_ev
#print axioms LibBernBridge.cell_hyp
#print axioms LibBernBridge.sub_pm1
#print axioms LibBernBridge.subAll_at
#print axioms LibBernBridge.sub_lh
#print axioms LibBernBridge.demo_t4
#print axioms LibBernBridge.demo_t6
