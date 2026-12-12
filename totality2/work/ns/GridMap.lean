/-
  ns/GridMap.lean — T37 goal NS-CN1c-6 (the grid inside the box): the grid point v ∈ {0, …, 2K}ⁿ sits at
  s_i = h·(v_i − K) in the box [−ρ, ρ]ⁿ, ρ = hK. The bottom face v_i = 0 goes to s_i = −ρ, the top face v_i = 2K to
  s_i = ρ, and grid neighbours (|v_i − w_i| ≤ 1, ns/Kuhn26.vert_close) are within h in every coordinate.
    castN_nn, castN_add', zero_add'', succ_add'', le_ex'   counting by hand
    gs, gs_bot, gs_top, gs_close, gs_box
  Lean 4 core plus lib/RatField, ns/Kuhn3. Proofs by hand.
-/
import lib.RatField
import ns.Kuhn3

namespace GridMap
open LibRat LibRing Kuhn3

theorem castN_nn : ∀ n : Nat, ratPos.nn (castN ratR n)
  | 0 => ratPos.nn_zero
  | n + 1 => by
    have e : castN ratR (n + 1) = ratR.add (ratR.mul ratR.one ratR.one) (castN ratR n) := by
      show ratR.add ratR.one (castN ratR n) = _
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_sq ratR.one) (castN_nn n)

theorem castN_add' (m : Nat) : ∀ n : Nat, castN ratR (m + n) = ratR.add (castN ratR m) (castN ratR n)
  | 0 => by
    show castN ratR m = ratR.add (castN ratR m) ratR.zero
    lib_ring
  | n + 1 => by
    show ratR.add ratR.one (castN ratR (m + n)) = ratR.add (castN ratR m) (ratR.add ratR.one (castN ratR n))
    rw [castN_add' m n]
    lib_ring

theorem zero_add'' : ∀ b : Nat, 0 + b = b
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (zero_add'' b)

theorem succ_add'' (a : Nat) : ∀ k : Nat, a + 1 + k = a + k + 1
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (succ_add'' a k)

theorem le_ex' : ∀ a b : Nat, a ≤ b → ∃ k, b = a + k
  | 0, b, _ => ⟨b, (zero_add'' b).symm⟩
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, b + 1, h => by
    obtain ⟨k, hk⟩ := le_ex' a b (Nat.le_of_succ_le_succ h)
    refine ⟨k, ?_⟩
    rw [hk]
    exact (succ_add'' a k).symm

/-- The box coordinate of the grid entry v_i. -/
def gs (h : Q) (K : Nat) (v : List Nat) (i : Nat) : Q :=
  ratR.mul h (ratR.add (castN ratR (atN v i)) (ratR.neg (castN ratR K)))

theorem gs_bot (h : Q) (K : Nat) (v : List Nat) (i : Nat) (h0 : atN v i = 0) :
    gs h K v i = ratR.neg (ratR.mul h (castN ratR K)) := by
  unfold gs
  rw [h0]
  show ratR.mul h (ratR.add ratR.zero (ratR.neg (castN ratR K))) = _
  lib_ring

theorem gs_top (h : Q) (K : Nat) (v : List Nat) (i : Nat) (h0 : atN v i = K + K) :
    gs h K v i = ratR.mul h (castN ratR K) := by
  unfold gs
  rw [h0, castN_add' K K]
  lib_ring

/-- **Grid neighbours are within h.** -/
theorem gs_close (h : Q) (hh : ratPos.nn h) (K : Nat) (v w : List Nat) (i : Nat) (hc : atN v i ≤ atN w i + 1) :
    ratPos.nn (ratR.add h (ratR.neg (ratR.add (gs h K v i) (ratR.neg (gs h K w i))))) := by
  obtain ⟨k, hk⟩ := le_ex' _ _ hc
  unfold gs
  have e1 : castN ratR (atN w i + 1) = ratR.add (castN ratR (atN v i)) (castN ratR k) := by
    rw [hk, castN_add']
  have e2 : castN ratR (atN w i + 1) = ratR.add ratR.one (castN ratR (atN w i)) := rfl
  rw [e2] at e1
  have e : ratR.add h (ratR.neg (ratR.add (ratR.mul h (ratR.add (castN ratR (atN v i)) (ratR.neg (castN ratR K))))
      (ratR.neg (ratR.mul h (ratR.add (castN ratR (atN w i)) (ratR.neg (castN ratR K)))))))
      = ratR.mul h (ratR.add (ratR.add ratR.one (castN ratR (atN w i))) (ratR.neg (castN ratR (atN v i)))) := by
    lib_ring
  rw [e, e1]
  have e3 : ratR.add (ratR.add (castN ratR (atN v i)) (castN ratR k)) (ratR.neg (castN ratR (atN v i)))
      = castN ratR k := by lib_ring
  rw [e3]
  exact ratPos.nn_mul _ _ hh (castN_nn k)

/-- **Grid points with entries ≤ 2K lie in the box.** -/
theorem gs_box (h : Q) (hh : ratPos.nn h) (K : Nat) (v : List Nat) (i : Nat) (hv : atN v i ≤ K + K) :
    ratPos.nn (ratR.add (gs h K v i) (ratR.mul h (castN ratR K))) ∧
      ratPos.nn (ratR.add (ratR.mul h (castN ratR K)) (ratR.neg (gs h K v i))) := by
  obtain ⟨k, hk⟩ := le_ex' _ _ hv
  unfold gs
  have e2 : castN ratR (K + K) = ratR.add (castN ratR (atN v i)) (castN ratR k) := by
    rw [hk, castN_add']
  rw [castN_add' K K] at e2
  refine ⟨?_, ?_⟩
  · have e : ratR.add (ratR.mul h (ratR.add (castN ratR (atN v i)) (ratR.neg (castN ratR K)))) (ratR.mul h (castN ratR K))
        = ratR.mul h (castN ratR (atN v i)) := by lib_ring
    rw [e]
    exact ratPos.nn_mul _ _ hh (castN_nn _)
  · have e : ratR.add (ratR.mul h (castN ratR K)) (ratR.neg (ratR.mul h (ratR.add (castN ratR (atN v i)) (ratR.neg (castN ratR K)))))
        = ratR.mul h (ratR.add (ratR.add (castN ratR K) (castN ratR K)) (ratR.neg (castN ratR (atN v i)))) := by lib_ring
    rw [e, e2]
    have e3 : ratR.add (ratR.add (castN ratR (atN v i)) (castN ratR k)) (ratR.neg (castN ratR (atN v i))) = castN ratR k := by
      lib_ring
    rw [e3]
    exact ratPos.nn_mul _ _ hh (castN_nn k)

end GridMap

#print axioms GridMap.castN_nn
#print axioms GridMap.castN_add'
#print axioms GridMap.zero_add''
#print axioms GridMap.succ_add''
#print axioms GridMap.le_ex'
#print axioms GridMap.gs
#print axioms GridMap.gs_bot
#print axioms GridMap.gs_top
#print axioms GridMap.gs_close
#print axioms GridMap.gs_box
