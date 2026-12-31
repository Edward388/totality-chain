/-
  ym/FarkasQ — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 30b-1): the lemma of Farkas over the rationals.
  ks is a list of coordinates, dt a y = Σ a_b y_b over ks, l a list of points s with vectors a s, and c a vector.
    dt_r, dt_l   dt is linear in both arguments
    zero_sq      Σ c_b² = 0 gives c_b = 0
    farkas       **c is a sum of the vectors a s, s in l, with weights ≥ 0, or some y has dt (a s) y ≥ 0 for every s in l and dt c y < 0**
  Lean 4 core only, no axioms.
-/
import ym.CubLink

namespace FarkasQ

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing SphPos
open GaussSum (sm)
open CubLink (sm_cm)
open YMChain (Pos)

section
variable {A B : Type} (ks : List B)

def dt (a y : B → Q) : Q := sm ratR (fun b => ratR.mul (a b) (y b)) ks

theorem sm_li {C : Type} (f g : C → Q) (k : Q) : ∀ l : List C, sm ratR (fun c => ratR.add (f c) (ratR.mul k (g c))) l = ratR.add (sm ratR f l) (ratR.mul k (sm ratR g l))
  | [] => by
    show ratR.zero = ratR.add ratR.zero (ratR.mul k ratR.zero)
    lib_ring
  | c :: l => by
    show ratR.add (ratR.add (f c) (ratR.mul k (g c))) (sm ratR (fun c => ratR.add (f c) (ratR.mul k (g c))) l) = ratR.add (ratR.add (f c) (sm ratR f l)) (ratR.mul k (ratR.add (g c) (sm ratR g l)))
    rw [sm_li f g k l]
    lib_ring

theorem sm_n {C : Type} (f : C → Q) : ∀ l : List C, (∀ c, c ∈ l → ratO.le ratR.zero (f c)) → ratO.le ratR.zero (sm ratR f l)
  | [], _ => ratO.le_refl _
  | c :: l, h => UVRec.nn_add ratR ratO _ _ (h c (List.Mem.head _)) (sm_n f l (fun d hd => h d (List.Mem.tail _ hd)))

theorem dt_r (a y z : B → Q) (k : Q) : dt ks a (fun b => ratR.add (y b) (ratR.mul k (z b))) = ratR.add (dt ks a y) (ratR.mul k (dt ks a z)) :=
  (sm_cm _ (fun b => ratR.add (ratR.mul (a b) (y b)) (ratR.mul k (ratR.mul (a b) (z b)))) ks (fun b _ => by
    show ratR.mul (a b) (ratR.add (y b) (ratR.mul k (z b))) = ratR.add (ratR.mul (a b) (y b)) (ratR.mul k (ratR.mul (a b) (z b)))
    lib_ring)).trans (sm_li _ _ k ks)

theorem dt_l (a s y : B → Q) (k : Q) : dt ks (fun b => ratR.add (a b) (ratR.mul k (s b))) y = ratR.add (dt ks a y) (ratR.mul k (dt ks s y)) :=
  (sm_cm _ (fun b => ratR.add (ratR.mul (a b) (y b)) (ratR.mul k (ratR.mul (s b) (y b)))) ks (fun b _ => by
    show ratR.mul (ratR.add (a b) (ratR.mul k (s b))) (y b) = ratR.add (ratR.mul (a b) (y b)) (ratR.mul k (ratR.mul (s b) (y b)))
    lib_ring)).trans (sm_li _ _ k ks)

theorem dt_z (a : B → Q) : dt ks a (fun _ => ratR.zero) = ratR.zero := by
  have h := dt_r ks a (fun _ => ratR.zero) (fun _ => ratR.zero) (ratR.neg ratR.one)
  have e : dt ks a (fun _ => ratR.add ratR.zero (ratR.mul (ratR.neg ratR.one) ratR.zero)) = dt ks a (fun _ => ratR.zero) := sm_cm _ _ ks (fun b _ => by
    show ratR.mul (a b) (ratR.add ratR.zero (ratR.mul (ratR.neg ratR.one) ratR.zero)) = ratR.mul (a b) ratR.zero
    lib_ring)
  rw [← e, h]
  generalize dt ks a (fun _ => ratR.zero) = x
  lib_ring

theorem dt_s (a y : B → Q) (k : Q) : dt ks a (fun b => ratR.mul k (y b)) = ratR.mul k (dt ks a y) := by
  have h := dt_r ks a (fun _ => ratR.zero) y k
  rw [dt_z] at h
  refine Eq.trans (sm_cm _ _ ks (fun b _ => ?_)) (h.trans ?_)
  · show ratR.mul (a b) (ratR.mul k (y b)) = ratR.mul (a b) (ratR.add ratR.zero (ratR.mul k (y b)))
    lib_ring
  · generalize dt ks a y = x
    lib_ring

/-- two terms ≥ 0 with sum 0 -/
theorem nn_two (x y : Q) (hx : ratO.le ratR.zero x) (hy : ratO.le ratR.zero y) (h : ratR.add x y = ratR.zero) : x = ratR.zero ∧ y = ratR.zero := by
  have a : x = ratR.neg y := Eq.trans (b := ratR.add (ratR.add x y) (ratR.neg y)) (by lib_ring) (by
    rw [h]
    lib_ring)
  have b : ratO.le x ratR.zero := UVRec.of_cert ratR ratO _ _ _ hy (by
    rw [a]
    lib_ring)
  have c := ratO.le_antisymm _ _ b hx
  exact ⟨c, by
    rw [c] at h
    exact Eq.trans (b := ratR.add ratR.zero y) (by lib_ring) h⟩

theorem mul_z (x : Q) (h : ratR.mul x x = ratR.zero) : x = ratR.zero := by
  cases LibSqrtLip.decQ x ratR.zero with
  | isTrue e => exact e
  | isFalse e =>
    have i := mul_invQ x e
    refine Eq.trans (b := ratR.mul (ratR.mul x x) (invQ x)) ?_ (by
      rw [h]
      lib_ring)
    refine Eq.trans (b := ratR.mul x (ratR.mul x (invQ x))) ?_ (by lib_ring)
    rw [show ratR.mul x (invQ x) = ratR.one from i]
    lib_ring

theorem zero_sq (c : B → Q) : ∀ ks : List B, dt ks c c = ratR.zero → ∀ b, b ∈ ks → c b = ratR.zero
  | [], _, _, h => nomatch h
  | d :: ks, h, b, hb => by
    obtain ⟨p, q⟩ := nn_two _ _ (sq0 (c d)) (sm_n _ ks (fun e _ => sq0 (c e))) h
    cases hb with
    | head => exact mul_z _ p
    | tail _ k => exact zero_sq c ks q b k

/-- c is a sum of vectors a s with weights ≥ 0 -/
def Comb (l : List A) (a : A → B → Q) (c : B → Q) : Prop := ∃ W : List (A × Q), (∀ p, p ∈ W → p.1 ∈ l ∧ ratO.le ratR.zero p.2) ∧
  ∀ b, b ∈ ks → sm ratR (fun p => ratR.mul p.2 (a p.1 b)) W = c b

/-- y separates c from the vectors a s -/
def Sep (l : List A) (a : A → B → Q) (c : B → Q) : Prop := ∃ y : B → Q, (∀ s, s ∈ l → ratO.le ratR.zero (dt ks (a s) y)) ∧ Pos ratR ratO (ratR.neg (dt ks c y))

/-- **the lemma of Farkas** -/
theorem farkas : ∀ (l : List A) (a : A → B → Q) (c : B → Q), Comb ks l a c ∨ Sep ks l a c
  | [], a, c => by
    cases LibSqrtLip.decQ (dt ks c c) ratR.zero with
    | isTrue e => exact Or.inl ⟨[], (fun _ h => nomatch h), fun b hb => (zero_sq c ks e b hb).symm⟩
    | isFalse e =>
      refine Or.inr ⟨fun b => ratR.mul (ratR.neg ratR.one) (c b), (fun _ h => nomatch h), ?_⟩
      rw [dt_s, show ratR.neg (ratR.mul (ratR.neg ratR.one) (dt ks c c)) = dt ks c c by lib_ring]
      exact ⟨sm_n _ ks (fun b _ => sq0 (c b)), e⟩
  | s :: l, a, c => by
    cases farkas l a c with
    | inl h =>
      obtain ⟨W, h1, h2⟩ := h
      exact Or.inl ⟨W, fun p hp => ⟨List.Mem.tail _ (h1 p hp).1, (h1 p hp).2⟩, h2⟩
    | inr h =>
      obtain ⟨y, h1, h2⟩ := h
      have done : ratO.le ratR.zero (dt ks (a s) y) → Comb ks (s :: l) a c ∨ Sep ks (s :: l) a c := fun h0 =>
        Or.inr ⟨y, fun t ht => by
          cases ht with
          | head => exact h0
          | tail _ k => exact h1 t k, h2⟩
      cases LibSqrtLip.decQ (dt ks (a s) y) ratR.zero with
      | isTrue e => exact done (R2aAbs.leq ratR ratO _ _ e.symm)
      | isFalse e =>
        cases ratO.le_total ratR.zero (dt ks (a s) y) with
        | inl h0 => exact done h0
        | inr h0 =>
          have tp : Pos ratR ratO (ratR.neg (dt ks (a s) y)) := ⟨UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ h0) (by lib_ring), fun k => e (by
            refine Eq.trans (b := ratR.neg (ratR.neg (dt ks (a s) y))) (by lib_ring) ?_
            rw [k]
            lib_ring)⟩
          have up := inv_pos _ tp
          have ui := mul_invQ _ tp.2
          have ui' : ratR.mul (ratR.neg (dt ks (a s) y)) (invQ (ratR.neg (dt ks (a s) y))) = ratR.one := ui
          generalize invQ (ratR.neg (dt ks (a s) y)) = u at up ui'
          have hs : dt ks (a s) (fun b => ratR.mul u (y b)) = ratR.neg ratR.one := by
            rw [dt_s, ← ui']
            lib_ring
          have hj : ∀ t, t ∈ l → ratO.le ratR.zero (dt ks (a t) (fun b => ratR.mul u (y b))) := fun t ht => by
            rw [dt_s]
            exact ratO.mul_nonneg _ _ up.1 (h1 t ht)
          have hc : ratO.le ratR.zero (ratR.neg (dt ks c (fun b => ratR.mul u (y b)))) := by
            rw [dt_s, show ratR.neg (ratR.mul u (dt ks c y)) = ratR.mul u (ratR.neg (dt ks c y)) by lib_ring]
            exact ratO.mul_nonneg _ _ up.1 h2.1
          generalize (fun b => ratR.mul u (y b)) = z at hs hj hc
          cases farkas l (fun t b => ratR.add (a t b) (ratR.mul (dt ks (a t) z) (a s b))) (fun b => ratR.add (c b) (ratR.mul (dt ks c z) (a s b))) with
          | inl h =>
            obtain ⟨W, g1, g2⟩ := h
            refine Or.inl ⟨(s, ratR.add (sm ratR (fun p => ratR.mul p.2 (dt ks (a p.1) z)) W) (ratR.neg (dt ks c z))) :: W, fun p hp => ?_, fun b hb => ?_⟩
            · cases hp with
              | head => exact ⟨List.Mem.head _, UVRec.nn_add ratR ratO _ _ (sm_n _ W (fun p hp => ratO.mul_nonneg _ _ (g1 p hp).2 (hj _ (g1 p hp).1))) hc⟩
              | tail _ k => exact ⟨List.Mem.tail _ (g1 p k).1, (g1 p k).2⟩
            · have g := g2 b hb
              have g' : sm ratR (fun p => ratR.mul p.2 (ratR.add (a p.1 b) (ratR.mul (dt ks (a p.1) z) (a s b)))) W = ratR.add (c b) (ratR.mul (dt ks c z) (a s b)) := g
              rw [sm_cm _ (fun p => ratR.add (ratR.mul p.2 (a p.1 b)) (ratR.mul (a s b) (ratR.mul p.2 (dt ks (a p.1) z)))) W (fun p _ => by
                show ratR.mul p.2 (ratR.add (a p.1 b) (ratR.mul (dt ks (a p.1) z) (a s b))) = ratR.add (ratR.mul p.2 (a p.1 b)) (ratR.mul (a s b) (ratR.mul p.2 (dt ks (a p.1) z)))
                lib_ring), sm_li] at g'
              show ratR.add (ratR.mul (ratR.add (sm ratR (fun p => ratR.mul p.2 (dt ks (a p.1) z)) W) (ratR.neg (dt ks c z))) (a s b)) (sm ratR (fun p => ratR.mul p.2 (a p.1 b)) W) = c b
              generalize sm ratR (fun p => ratR.mul p.2 (dt ks (a p.1) z)) W = X at g' ⊢
              generalize sm ratR (fun p => ratR.mul p.2 (a p.1 b)) W = Y at g' ⊢
              generalize dt ks c z = k at g' ⊢
              refine Eq.trans (b := ratR.add (ratR.add Y (ratR.mul (a s b) X)) (ratR.neg (ratR.mul k (a s b)))) (by lib_ring) ?_
              rw [g']
              lib_ring
          | inr h =>
            obtain ⟨v, g1, g2⟩ := h
            refine Or.inr ⟨fun b => ratR.add (v b) (ratR.mul (dt ks (a s) v) (z b)), fun t ht => ?_, ?_⟩
            · cases ht with
              | head =>
                rw [dt_r, hs]
                exact R2aAbs.leq ratR ratO _ _ (by
                  generalize dt ks (a s) v = x
                  lib_ring)
              | tail _ k =>
                have g := g1 t k
                have g' : ratO.le ratR.zero (dt ks (fun b => ratR.add (a t b) (ratR.mul (dt ks (a t) z) (a s b))) v) := g
                rw [dt_l] at g'
                rw [dt_r]
                refine UVRec.of_cert ratR ratO _ _ _ g' ?_
                generalize dt ks (a s) v = x
                generalize dt ks (a t) z = x'
                lib_ring
            · rw [dt_l] at g2
              rw [dt_r]
              have q : ratR.neg (ratR.add (dt ks c v) (ratR.mul (dt ks (a s) v) (dt ks c z))) = ratR.neg (ratR.add (dt ks c v) (ratR.mul (dt ks c z) (dt ks (a s) v))) := by
                generalize dt ks (a s) v = x
                generalize dt ks c z = x'
                lib_ring
              rw [q]
              exact g2

end

end FarkasQ

#print axioms FarkasQ.sm_li
#print axioms FarkasQ.sm_n
#print axioms FarkasQ.dt_r
#print axioms FarkasQ.dt_l
#print axioms FarkasQ.dt_z
#print axioms FarkasQ.dt_s
#print axioms FarkasQ.nn_two
#print axioms FarkasQ.mul_z
#print axioms FarkasQ.zero_sq
#print axioms FarkasQ.farkas
