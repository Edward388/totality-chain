/-
  lang/BoxMono — T51 / G4 (b1) at all n, (sw1b′) tool: **a sum over the box [−a, a]² of a function supported in it is
  the same over any larger box [−b, b]²** (HeckeMult.box), so the counts R(d) = Σ_{box(12d)} [primary, N = d] for all
  d | n can be read on the one box of n:
    dsym       δ(x, w) = δ(w, x)
    pick       F supported in [−a, a]², a ≤ b ⇒ Σ_{w ∈ box b} δ(w, x) F(w) = F(x)
    spread     F supported in [−a, a]² ⇒ F(w) = (Σ_{x ∈ box a} δ(x, w)) F(w)
    box_mono   F supported in [−a, a]², a ≤ b ⇒ Σ_{box a} F = Σ_{box b} F
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.HeckeMult

namespace BoxMono

open FTAChain DetChain YMChain FiniteRecChain HeckeMult

theorem dsym {R G : Type} [DecidableEq G] (Rg : CRing R) (x w : G) : delta Rg x w = delta Rg w x := by
  unfold delta
  by_cases h : x = w
  · rw [ite_pos' _ _ h, ite_pos' _ _ h.symm]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h e.symm)]

theorem pick {R : Type} (Rg : CRing R) (F : Int × Int → R) (a b : Nat) (hab : a ≤ b)
    (hF : ∀ w : Int × Int, ¬ (Int.natAbs w.1 ≤ a ∧ Int.natAbs w.2 ≤ a) → F w = Rg.zero) (x : Int × Int) :
    sumK Rg (fun w => Rg.mul (delta Rg w x) (F w)) (box b) = F x := by
  rw [delta_sum]
  by_cases hx : Int.natAbs x.1 ≤ a ∧ Int.natAbs x.2 ≤ a
  · rw [count_box Rg x b (Nat.le_trans hx.1 hab) (Nat.le_trans hx.2 hab)]
    exact Rg.one_mul _
  · rw [hF x hx]
    exact DetChain.mul_zero Rg _

theorem spread {R : Type} (Rg : CRing R) (F : Int × Int → R) (a : Nat)
    (hF : ∀ w : Int × Int, ¬ (Int.natAbs w.1 ≤ a ∧ Int.natAbs w.2 ≤ a) → F w = Rg.zero) (w : Int × Int) :
    F w = Rg.mul (sumK Rg (fun x => delta Rg x w) (box a)) (F w) := by
  by_cases hw : Int.natAbs w.1 ≤ a ∧ Int.natAbs w.2 ≤ a
  · rw [count_box Rg w a hw.1 hw.2, Rg.one_mul]
  · rw [hF w hw, DetChain.mul_zero Rg]

theorem box_mono {R : Type} (Rg : CRing R) (F : Int × Int → R) (a b : Nat) (hab : a ≤ b)
    (hF : ∀ w : Int × Int, ¬ (Int.natAbs w.1 ≤ a ∧ Int.natAbs w.2 ≤ a) → F w = Rg.zero) :
    sumK Rg F (box a) = sumK Rg F (box b) := by
  have e1 : sumK Rg F (box b)
      = sumK Rg (fun w => sumK Rg (fun x => Rg.mul (delta Rg x w) (F w)) (box a)) (box b) :=
    sumK_ext Rg _ _ (fun w => (spread Rg F a hF w).trans (sumK_mul Rg (F w) (fun x => delta Rg x w) (box a))) _
  have e2 : sumK Rg (fun w => sumK Rg (fun x => Rg.mul (delta Rg x w) (F w)) (box a)) (box b)
      = sumK Rg (fun x => sumK Rg (fun w => Rg.mul (delta Rg x w) (F w)) (box b)) (box a) :=
    sumK_swap Rg (fun w x => Rg.mul (delta Rg x w) (F w)) (box a) (box b)
  have e3 : ∀ x : Int × Int, sumK Rg (fun w => Rg.mul (delta Rg x w) (F w)) (box b) = F x := fun x =>
    (sumK_ext Rg _ (fun w => Rg.mul (delta Rg w x) (F w)) (fun w => by rw [dsym Rg x w]) _).trans
      (pick Rg F a b hab hF x)
  exact ((sumK_ext Rg _ _ (fun x => (e3 x).symm) _).trans e2.symm).trans e1.symm

end BoxMono

#print axioms BoxMono.dsym
#print axioms BoxMono.pick
#print axioms BoxMono.spread
#print axioms BoxMono.box_mono
