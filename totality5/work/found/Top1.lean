/-
  T193 (topological), part 1. found/Top1 — ordered fields (a commutative
  ring with inverses of nonzero elements and a strict total order compatible
  with + and ·), and the one-variable facts the plane geometry needs:
  * order lemmas (differences, negation, products, inverses);
  * the intermediate value theorem for affine functions
    t ↦ a + t·(b − a): a sign change on [0, 1] has a zero t* = −a/(b − a);
  * an affine function without zero on [0, 1] keeps its sign;
  * convex combinations of strictly ordered pairs stay strictly ordered.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import lib.RingTac

namespace Found

namespace TP

open DetChain LibRing

structure OF where
  K : Type
  R : CRing K
  lt : K → K → Prop
  inv : K → K
  mul_inv : ∀ a, a ≠ R.zero → R.mul a (inv a) = R.one
  irr : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt : ∀ a b c, lt a b → lt (R.add a c) (R.add b c)
  mul_pos : ∀ a b, lt R.zero a → lt R.zero b → lt R.zero (R.mul a b)
  zero_lt_one : lt R.zero R.one

variable (F : OF)

def le (a b : F.K) : Prop := F.lt a b ∨ a = b

/-- the affine function through a (at 0) and b (at 1) -/
def lin (a b t : F.K) : F.K := F.R.add a (F.R.mul t (sub F.R b a))

theorem lt_asymm {a b : F.K} (h : F.lt a b) : ¬ F.lt b a := fun h' => F.irr a (F.trans a b a h h')

theorem lt_ne {a b : F.K} (h : F.lt a b) : a ≠ b := fun e => F.irr a (by rw [← e] at h; exact h)

theorem sub_pos {a b : F.K} (h : F.lt a b) : F.lt F.R.zero (sub F.R b a) := by
  have := F.add_lt a b (F.R.neg a) h
  rw [show F.R.add a (F.R.neg a) = F.R.zero by lib_ring] at this
  exact this

theorem pos_sub {a b : F.K} (h : F.lt F.R.zero (sub F.R b a)) : F.lt a b := by
  have := F.add_lt _ _ a h
  rw [show F.R.add F.R.zero a = a by lib_ring, show F.R.add (sub F.R b a) a = b by lib_ring] at this
  exact this

theorem neg_pos {a : F.K} (h : F.lt a F.R.zero) : F.lt F.R.zero (F.R.neg a) := by
  have := sub_pos F h
  rw [show sub F.R F.R.zero a = F.R.neg a by lib_ring] at this
  exact this

theorem mul_lt_pos {a b c : F.K} (hc : F.lt F.R.zero c) (h : F.lt a b) : F.lt (F.R.mul a c) (F.R.mul b c) := by
  apply pos_sub F
  rw [show sub F.R (F.R.mul b c) (F.R.mul a c) = F.R.mul (sub F.R b a) c by lib_ring]
  exact F.mul_pos _ _ (sub_pos F h) hc

theorem zero_ne_one : F.R.zero ≠ F.R.one := lt_ne F F.zero_lt_one

theorem inv_pos {a : F.K} (h : F.lt F.R.zero a) : F.lt F.R.zero (F.inv a) := by
  have ha : a ≠ F.R.zero := fun e => F.irr _ (by rw [e] at h; exact h)
  have hm := F.mul_inv a ha
  match F.tri F.R.zero (F.inv a) with
  | .inl hp => exact hp
  | .inr (.inl e) =>
    rw [← e, show F.R.mul a F.R.zero = F.R.zero by lib_ring] at hm
    exact absurd hm (zero_ne_one F)
  | .inr (.inr hn) =>
    have h2 := F.mul_pos _ _ h (neg_pos F hn)
    rw [show F.R.mul a (F.R.neg (F.inv a)) = F.R.neg (F.R.mul a (F.inv a)) by lib_ring, hm] at h2
    have h3 := F.add_lt _ _ F.R.one h2
    rw [show F.R.add F.R.zero F.R.one = F.R.one by lib_ring,
      show F.R.add (F.R.neg F.R.one) F.R.one = F.R.zero by lib_ring] at h3
    exact absurd F.zero_lt_one (lt_asymm F h3)

theorem lt_of_le_of_lt {a b c : F.K} (h1 : le F a b) (h2 : F.lt b c) : F.lt a c :=
  h1.elim (fun h => F.trans a b c h h2) (fun e => e ▸ h2)

theorem lt_of_lt_of_le {a b c : F.K} (h1 : F.lt a b) (h2 : le F b c) : F.lt a c :=
  h2.elim (fun h => F.trans a b c h1 h) (fun e => e ▸ h1)

theorem add_pos {a b : F.K} (ha : F.lt F.R.zero a) (hb : F.lt F.R.zero b) : F.lt F.R.zero (F.R.add a b) := by
  have h := F.add_lt _ _ b ha
  rw [show F.R.add F.R.zero b = b by lib_ring] at h
  exact F.trans _ _ _ hb h

theorem add_nn_pos {a b : F.K} (ha : le F F.R.zero a) (hb : F.lt F.R.zero b) : F.lt F.R.zero (F.R.add a b) :=
  ha.elim (fun h => add_pos F h hb) (fun e => by rw [← e, show F.R.add F.R.zero b = b by lib_ring]; exact hb)

theorem mul_nn {a b : F.K} (ha : le F F.R.zero a) (hb : le F F.R.zero b) : le F F.R.zero (F.R.mul a b) :=
  ha.elim (fun h => hb.elim (fun h' => .inl (F.mul_pos _ _ h h'))
      (fun e => .inr (by rw [← e, show F.R.mul a F.R.zero = F.R.zero by lib_ring])))
    (fun e => .inr (by rw [← e, show F.R.mul F.R.zero b = F.R.zero by lib_ring]))

/-! ## affine functions on [0, 1] -/

theorem ivt_lin {a b : F.K} (ha : F.lt a F.R.zero) (hb : F.lt F.R.zero b) :
    ∃ t, F.lt F.R.zero t ∧ F.lt t F.R.one ∧ lin F a b t = F.R.zero := by
  have hd : F.lt F.R.zero (sub F.R b a) := sub_pos F (F.trans _ _ _ ha hb)
  have hdne : sub F.R b a ≠ F.R.zero := fun e => F.irr _ (by rw [e] at hd; exact hd)
  have hi := F.mul_inv _ hdne
  refine ⟨F.R.mul (F.R.neg a) (F.inv (sub F.R b a)), F.mul_pos _ _ (neg_pos F ha) (inv_pos F hd), ?_, ?_⟩
  · apply pos_sub F
    have e : sub F.R F.R.one (F.R.mul (F.R.neg a) (F.inv (sub F.R b a))) = F.R.mul b (F.inv (sub F.R b a)) := by
      calc sub F.R F.R.one (F.R.mul (F.R.neg a) (F.inv (sub F.R b a)))
          = sub F.R (F.R.mul (sub F.R b a) (F.inv (sub F.R b a))) (F.R.mul (F.R.neg a) (F.inv (sub F.R b a))) := by rw [hi]
        _ = F.R.mul b (F.inv (sub F.R b a)) := by lib_ring
    rw [e]
    exact F.mul_pos _ _ hb (inv_pos F hd)
  · unfold lin
    calc F.R.add a (F.R.mul (F.R.mul (F.R.neg a) (F.inv (sub F.R b a))) (sub F.R b a))
        = F.R.add a (F.R.mul (F.R.neg a) (F.R.mul (sub F.R b a) (F.inv (sub F.R b a)))) := by lib_ring
      _ = F.R.zero := by rw [hi]; lib_ring

def In01 (t : F.K) : Prop := le F F.R.zero t ∧ le F t F.R.one

theorem lin_zero (a b : F.K) : lin F a b F.R.zero = a := by unfold lin; lib_ring

theorem lin_one (a b : F.K) : lin F a b F.R.one = b := by unfold lin; lib_ring

/-- an affine function without zero on [0, 1] keeps its sign -/
theorem keep_neg {a b : F.K} (hz : ∀ t, In01 F t → lin F a b t ≠ F.R.zero) (ha : F.lt a F.R.zero) : F.lt b F.R.zero :=
  match F.tri b F.R.zero with
  | .inl h => h
  | .inr (.inl e) => absurd (by rw [lin_one, e]) (hz F.R.one ⟨.inl F.zero_lt_one, .inr rfl⟩)
  | .inr (.inr h) => match ivt_lin F ha h with
    | ⟨t, h0, h1, e⟩ => absurd e (hz t ⟨.inl h0, .inl h1⟩)

theorem neg_lin (a b t : F.K) : lin F (F.R.neg a) (F.R.neg b) t = F.R.neg (lin F a b t) := by unfold lin; lib_ring

theorem keep_pos {a b : F.K} (hz : ∀ t, In01 F t → lin F a b t ≠ F.R.zero) (ha : F.lt F.R.zero a) : F.lt F.R.zero b := by
  have hn : F.lt (F.R.neg a) F.R.zero := by
    have := F.add_lt _ _ (F.R.neg a) ha
    rw [show F.R.add F.R.zero (F.R.neg a) = F.R.neg a by lib_ring, show F.R.add a (F.R.neg a) = F.R.zero by lib_ring] at this
    exact this
  have h := keep_neg F (a := F.R.neg a) (b := F.R.neg b) (fun t ht e => hz t ht (by
    rw [neg_lin] at e
    calc lin F a b t = F.R.neg (F.R.neg (lin F a b t)) := by lib_ring
      _ = F.R.zero := by rw [e]; lib_ring)) hn
  have := neg_pos F h
  rw [show F.R.neg (F.R.neg b) = b by lib_ring] at this
  exact this

/-- convex combinations keep a strict order -/
theorem lin_lt {a b c d t : F.K} (h1 : F.lt a c) (h2 : F.lt b d) (ht : In01 F t) :
    F.lt (lin F a b t) (lin F c d t) := by
  apply pos_sub F
  have e : sub F.R (lin F c d t) (lin F a b t) =
      F.R.add (F.R.mul (sub F.R F.R.one t) (sub F.R c a)) (F.R.mul t (sub F.R d b)) := by unfold lin; lib_ring
  rw [e]
  have h1t : le F F.R.zero (sub F.R F.R.one t) := ht.2.elim (fun h => .inl (sub_pos F h))
    (fun e => .inr (by rw [e]; lib_ring))
  match ht.1 with
  | .inl hp => exact add_nn_pos F (mul_nn F h1t (.inl (sub_pos F h1))) (F.mul_pos _ _ hp (sub_pos F h2))
  | .inr e =>
    rw [← e, show F.R.add (F.R.mul (sub F.R F.R.one F.R.zero) (sub F.R c a)) (F.R.mul F.R.zero (sub F.R d b))
      = sub F.R c a by lib_ring]
    exact sub_pos F h1

end TP

end Found

#print axioms Found.TP.inv_pos
#print axioms Found.TP.ivt_lin
#print axioms Found.TP.keep_neg
#print axioms Found.TP.keep_pos
#print axioms Found.TP.lin_lt
#print axioms Found.TP.lt_asymm
#print axioms Found.TP.lt_ne
#print axioms Found.TP.sub_pos
#print axioms Found.TP.pos_sub
#print axioms Found.TP.neg_pos
#print axioms Found.TP.mul_lt_pos
#print axioms Found.TP.zero_ne_one
#print axioms Found.TP.lt_of_le_of_lt
#print axioms Found.TP.lt_of_lt_of_le
#print axioms Found.TP.add_pos
#print axioms Found.TP.add_nn_pos
#print axioms Found.TP.mul_nn
#print axioms Found.TP.lin_zero
#print axioms Found.TP.lin_one
#print axioms Found.TP.neg_lin
