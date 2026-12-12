/-
  ym/IdThmR — T45, G35b-2 (step D2a): the identity theorem without excluded middle.
    allZ_cancel   LibPoly.allZ_of_roots with "cancellation by a nonzero factor" instead of NoZD
    cancel_O      an ordered ring cancels nonzero factors (le_total + pos_mul_eq_zero)
    idThm_R       IdThm over an ordered ring with 0 ≤ 1 ≠ 0, points 0, 1, …, n (castN)
  Lean 4 core only, no axioms.
-/
import ym.HomogId
import ym.SU2CharExp
import ym.MatId

namespace IdThmR

open DetChain LibRing LibSum Homog HomogId LibPoly YMChain

variable {R : Type} (K : CRing R)

def Cancel : Prop := ∀ a b : R, a ≠ K.zero → K.mul a b = K.zero → b = K.zero

theorem allZ_cancel (hC : Cancel K) : ∀ (l p : List R), Dist l → p.length ≤ l.length →
    (∀ x, x ∈ l → ev K p x = K.zero) → AllZ K p
  | [], p, _, hl, _ => by rw [le_zero_nil hl]; trivial
  | _ :: _, [], _, _, _ => trivial
  | a :: l, c :: p, hd, hl, hr => by
    have ha : ev K (c :: p) a = K.zero := hr a (List.Mem.head l)
    apply allZ_of_quot K a (c :: p) _ (by rw [remainder]; exact ha)
    apply allZ_cancel hC l (divLin K a (c :: p)).1 hd.2
    · rw [len_quot']; exact Nat.le_of_succ_le_succ hl
    · intro b hb
      have e := factor K a b (c :: p) ha
      rw [hr b (List.Mem.tail a hb)] at e
      have hne : sub K b a ≠ K.zero := fun h0 => by
        have hba : b = a := by
          have : b = K.add (sub K b a) a := by lib_ring
          rw [this, h0, K.zero_add]
        exact hd.1 b hb hba
      exact hC _ _ hne e.symm

theorem coeff_eq_c (hC : Cancel K) (n : Nat) (pts : List R) (hd : Dist pts) (hl : n + 1 ≤ pts.length) : IdThm K n pts := by
  intro c d h
  let f : Nat → R := fun m => K.add (c m) (K.neg (d m))
  have hz : AllZ K ((rng (n + 1)).map f) := by
    apply allZ_cancel K hC pts _ hd (by rw [len_map_rng]; exact hl)
    intro x hx
    rw [ev_map_rng]
    have hx' := h x hx
    unfold hev at hx'
    have ec : sum (toSemi K) (fun m => K.mul (c m) (K.mul (pw K x m) (pw K K.one (n - m)))) (rng (n + 1))
        = sum (toSemi K) (fun m => K.mul (c m) (pw K x m)) (rng (n + 1)) :=
      sum_ext (toSemi K) _ _ (fun m => by show _ = _; rw [pw_one]; lib_ring) _
    have ed : sum (toSemi K) (fun m => K.mul (d m) (K.mul (pw K x m) (pw K K.one (n - m)))) (rng (n + 1))
        = sum (toSemi K) (fun m => K.mul (d m) (pw K x m)) (rng (n + 1)) :=
      sum_ext (toSemi K) _ _ (fun m => by show _ = _; rw [pw_one]; lib_ring) _
    rw [ec, ed] at hx'
    have e : sum (toSemi K) (fun m => K.mul (f m) (pw K x m)) (rng (n + 1))
        = K.add (sum (toSemi K) (fun m => K.mul (c m) (pw K x m)) (rng (n + 1)))
            (K.neg (sum (toSemi K) (fun m => K.mul (d m) (pw K x m)) (rng (n + 1)))) := by
      rw [show K.neg (sum (toSemi K) (fun m => K.mul (d m) (pw K x m)) (rng (n + 1)))
          = sum (toSemi K) (fun m => K.neg (K.mul (d m) (pw K x m))) (rng (n + 1)) from (sum_neg K _ _).symm]
      rw [← Homog.sum_addK]
      exact sum_ext (toSemi K) _ _ (fun m => by show K.mul (K.add (c m) (K.neg (d m))) (pw K x m) = _; lib_ring) _
    rw [e, hx', K.add_neg]
  intro m hm
  have z := allZ_map_rng K f (n + 1) hz m hm
  have : c m = K.add (K.add (c m) (K.neg (d m))) (d m) := by lib_ring
  rw [this]; show K.add (f m) (d m) = d m; rw [z, K.zero_add]

theorem cancel_O (O : ORing K) : Cancel K := by
  intro a b ha hab
  cases O.le_total K.zero a with
  | inl h => exact O.pos_mul_eq_zero a b h ha hab
  | inr h =>
    have hn : O.le K.zero (K.neg a) := by
      have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a)); rw [K.add_neg, K.zero_add] at this; exact this
    have hn0 : K.neg a ≠ K.zero := fun e => ha (by
      have : a = K.neg (K.neg a) := by lib_ring
      rw [this, e]; lib_ring)
    exact O.pos_mul_eq_zero _ b hn hn0 (by rw [show K.mul (K.neg a) b = K.neg (K.mul a b) by lib_ring, hab]; lib_ring)

variable (O : ORing K)

/-- points 0, 1, …, n -/
def pts (N : Nat) : List R := (rng N).map (SU2Char.cN K)

theorem cN_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (k : Nat) : SU2Char.cN K (k + 1) ≠ K.zero := by
  intro e
  have l : O.le K.one (SU2Char.cN K (k + 1)) := by
    have := SU2CharExp.cN_mono K O h1 1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    rw [show SU2Char.cN K 1 = K.one by show K.add K.one K.zero = K.one; lib_ring] at this; exact this
  rw [e] at l
  exact h10 (O.le_antisymm _ _ l h1)

theorem dist_app (a : R) : ∀ l : List R, Dist l → (∀ b, b ∈ l → b ≠ a) → Dist (l ++ [a])
  | [], _, _ => by show Dist [a]; exact ⟨(fun b hb => nomatch hb), trivial⟩
  | c :: l, hd, hb => by
    refine ⟨fun b hbm => ?_, dist_app a l hd.2 (fun b h => hb b (List.Mem.tail c h))⟩
    cases LibBinom.mem_app_single hbm with
    | inl h => exact hd.1 b h
    | inr h => rw [h]; exact fun e => hb c (List.Mem.head l) e.symm

theorem mem_map_rng {f : Nat → R} {b : R} : ∀ {N : Nat}, b ∈ (rng N).map f → ∃ i, i < N ∧ b = f i
  | 0, h => nomatch h
  | N + 1, h => by
    have h' : b ∈ (rng N).map f ++ [f N] := by
      have e : (rng (N + 1)).map f = (rng N).map f ++ [f N] := map_app f (rng N) [N]
      rw [← e]; exact h
    cases LibBinom.mem_app_single h' with
    | inl hl => obtain ⟨i, hi, e⟩ := mem_map_rng hl; exact ⟨i, Nat.lt_succ_of_lt hi, e⟩
    | inr hr => exact ⟨N, Nat.lt_succ_self N, hr⟩

theorem cN_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) {i N : Nat} (hi : i < N) : SU2Char.cN K i ≠ SU2Char.cN K N := by
  obtain ⟨k, e⟩ := MatId.lt_split hi
  intro h
  have : SU2Char.cN K N = K.add (SU2Char.cN K i) (SU2Char.cN K (k + 1)) := by
    rw [e, show i + 1 + k = i + (k + 1) by lib_nat]; exact LibBinom.castN_add K i (k + 1)
  rw [← h] at this
  have z : SU2Char.cN K (k + 1) = K.zero := by
    have : K.add (SU2Char.cN K i) (SU2Char.cN K (k + 1)) = K.add (SU2Char.cN K i) K.zero := by rw [← this]; lib_ring
    have t := congrArg (fun z => K.add (K.neg (SU2Char.cN K i)) z) this
    have l1 : K.add (K.neg (SU2Char.cN K i)) (K.add (SU2Char.cN K i) (SU2Char.cN K (k + 1))) = SU2Char.cN K (k + 1) := by lib_ring
    have l2 : K.add (K.neg (SU2Char.cN K i)) (K.add (SU2Char.cN K i) K.zero) = K.zero := by lib_ring
    rw [l1, l2] at t; exact t
  exact cN_pos K O h1 h10 k z

theorem dist_pts (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) : ∀ N, Dist (pts K N)
  | 0 => trivial
  | N + 1 => by
    show Dist ((rng N ++ [N]).map (SU2Char.cN K))
    rw [map_app]
    show Dist ((rng N).map (SU2Char.cN K) ++ [SU2Char.cN K N])
    apply dist_app _ _ (dist_pts h1 h10 N)
    intro b hb
    obtain ⟨i, hi, e⟩ := mem_map_rng hb
    rw [e]; exact cN_ne K O h1 h10 hi

/-- **IdThm over an ordered ring at the points 0, …, n** -/
theorem idThm_R (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) : IdThm K n (pts K (n + 1)) :=
  coeff_eq_c K (cancel_O K O) n _ (dist_pts K O h1 h10 (n + 1)) (by unfold pts; rw [len_map_rng]; exact Nat.le_refl _)

end IdThmR

#print axioms IdThmR.allZ_cancel
#print axioms IdThmR.coeff_eq_c
#print axioms IdThmR.cancel_O
#print axioms IdThmR.cN_pos
#print axioms IdThmR.dist_pts
#print axioms IdThmR.idThm_R
