/-
  lib/Interp.lean — T46 shared library, cycle 263: interpolation polynomial (Newton form).

  Commutative ring K with an inverse function inv (x ≠ 0 ⇒ inv x · x = 1), point list ps = [(x_i, y_i)] (x_i distinct):
    mulLin r p      (X − r)·p,  length |p| + 1
    bas l           Π_{r ∈ l} (X − r),  length |l| + 1,  value prodX
    interp ps       P_{k+1} = P_k + (y − P_k(x))·inv(Π (x − x_j))·Π (X − x_j)
    interp_ok       (x, y) ∈ ps ⇒ P(x) = y
    len_interp      |P| ≤ |ps|   (degree < n)
    interp_unique   |p| ≤ |ps| and p matches at every point ⇒ p(z) = P(z) for all z   (no zero divisors)
  (Priority (b): polynomials.)
  Lean 4 core only, no axioms.
-/
import lib.Discriminant
import lib.EulerFF

namespace LibInterp
open DetChain LibRing LibPoly LibPolyFactor LibDisc

variable {R : Type} (K : CRing R)

def mulLin (r : R) (p : List R) : List R := addP K (K.zero :: p) (mulC K (K.neg r) p)

theorem len_addP_le : ∀ (p q : List R) (m : Nat), p.length ≤ m → q.length ≤ m → (addP K p q).length ≤ m
  | [], q, _, _, hq => hq
  | _ :: _, [], _, hp, _ => hp
  | a :: p, b :: q, m, hp, hq => by
    cases m with
    | zero => exact absurd hp (Nat.not_succ_le_zero _)
    | succ m =>
      show (addP K p q).length + 1 ≤ m + 1
      exact Nat.succ_le_succ (len_addP_le p q m (Nat.le_of_succ_le_succ hp) (Nat.le_of_succ_le_succ hq))

theorem len_mulC (c : R) (p : List R) : (mulC K c p).length = p.length := LibEulerFF.len_map _ p

theorem len_mulLin (r : R) (p : List R) : (mulLin K r p).length ≤ p.length + 1 :=
  len_addP_le K _ _ _ (Nat.le_refl _) (by rw [len_mulC]; exact Nat.le_succ _)

theorem ev_mulLin (r x : R) (p : List R) : ev K (mulLin K r p) x = K.mul (sub K x r) (ev K p x) := by
  unfold mulLin
  rw [ev_addP, ev_cons, ev_mulC]; unfold sub; lib_ring

def bas : List R → List R
  | [] => [K.one]
  | r :: l => mulLin K r (bas l)

theorem ev_bas (x : R) : ∀ l : List R, ev K (bas K l) x = prodX K x l
  | [] => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | r :: l => by show ev K (mulLin K r (bas K l)) x = K.mul (sub K x r) (prodX K x l); rw [ev_mulLin, ev_bas x l]

theorem len_bas : ∀ l : List R, (bas K l).length ≤ l.length + 1
  | [] => Nat.le_refl _
  | r :: l => Nat.le_trans (len_mulLin K r (bas K l)) (Nat.succ_le_succ (len_bas l))

theorem ev_allZ : ∀ (p : List R), AllZ K p → ∀ x, ev K p x = K.zero
  | [], _, _ => rfl
  | c :: p, ⟨hc, hp⟩, x => by rw [ev_cons, hc, ev_allZ p hp x]; lib_ring

def nodes (ps : List (R × R)) : List R := ps.map Prod.fst

variable (inv : R → R)

def interp : List (R × R) → List R
  | [] => []
  | (x, y) :: ps => addP K (interp ps)
      (mulC K (K.mul (sub K y (ev K (interp ps) x)) (inv (prodX K x (nodes ps)))) (bas K (nodes ps)))

theorem len_interp : ∀ ps : List (R × R), (interp K inv ps).length ≤ ps.length
  | [] => Nat.le_refl _
  | (x, y) :: ps => by
    show (addP K (interp K inv ps) _).length ≤ ps.length + 1
    apply len_addP_le K _ _ _ (Nat.le_succ_of_le (len_interp ps))
    rw [len_mulC]
    have := len_bas K (nodes ps)
    unfold nodes at this ⊢
    rw [LibEulerFF.len_map] at this; exact this

theorem ev_interp_cons (x y z : R) (ps : List (R × R)) :
    ev K (interp K inv ((x, y) :: ps)) z = K.add (ev K (interp K inv ps) z)
      (K.mul (K.mul (sub K y (ev K (interp K inv ps) x)) (inv (prodX K x (nodes ps)))) (prodX K z (nodes ps))) := by
  show ev K (addP K (interp K inv ps) (mulC K _ (bas K (nodes ps)))) z = _
  rw [ev_addP, ev_mulC, ev_bas]

/-- **Interpolation.** -/
theorem interp_ok (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x, x ≠ K.zero → K.mul (inv x) x = K.one) :
    ∀ ps : List (R × R), Dist (nodes ps) → ∀ x y, (x, y) ∈ ps → ev K (interp K inv ps) x = y
  | [], _, _, _, h => nomatch h
  | (a, b) :: ps, ⟨hn1, hn2⟩, x, y, h => by
    rw [ev_interp_cons]
    cases h with
    | head =>
      have hP : prodX K a (nodes ps) ≠ K.zero := prodX_ne K hK h10 a (nodes ps) hn1
      have := hinv _ hP
      rw [K.mul_assoc, this]; unfold sub; lib_ring
    | tail _ h' =>
      have hx : x ∈ nodes ps := LibFFInst.mem_map_of Prod.fst h'
      rw [prodX_root K x (nodes ps) hx, interp_ok hK h10 hinv ps hn2 x y h']; lib_ring

/-- **Uniqueness.** -/
theorem interp_unique (hK : NoZD K) (h10 : K.one ≠ K.zero) (hinv : ∀ x, x ≠ K.zero → K.mul (inv x) x = K.one)
    (ps : List (R × R)) (hd : Dist (nodes ps)) (p : List R) (hp : p.length ≤ ps.length)
    (hv : ∀ x y, (x, y) ∈ ps → ev K p x = y) (z : R) : ev K p z = ev K (interp K inv ps) z := by
  let d := addP K p (mulC K (K.neg K.one) (interp K inv ps))
  have hlen : d.length ≤ (nodes ps).length := by
    unfold nodes; rw [LibEulerFF.len_map]
    exact len_addP_le K _ _ _ hp (by rw [len_mulC]; exact len_interp K inv ps)
  have hz : ∀ x, x ∈ nodes ps → ev K d x = K.zero := by
    intro x hx
    obtain ⟨pr, hpr, e⟩ := LibEulerFF.mem_map_inv Prod.fst hx
    have hpr' : (x, pr.2) ∈ ps := by rw [← e]; exact hpr
    show ev K (addP K p (mulC K (K.neg K.one) (interp K inv ps))) x = K.zero
    rw [ev_addP, ev_mulC, hv x pr.2 hpr', interp_ok K inv hK h10 hinv ps hd x pr.2 hpr']; lib_ring
  have hA := allZ_of_roots K hK (nodes ps) d hd hlen hz
  have ez : ev K d z = K.zero := ev_allZ K d hA z
  have : ev K p z = K.add (ev K d z) (ev K (interp K inv ps) z) := by
    show ev K p z = K.add (ev K (addP K p (mulC K (K.neg K.one) (interp K inv ps))) z) (ev K (interp K inv ps) z)
    rw [ev_addP, ev_mulC]; lib_ring
  rw [this, ez]; lib_ring

end LibInterp

#print axioms LibInterp.ev_bas
#print axioms LibInterp.len_interp
#print axioms LibInterp.interp_ok
#print axioms LibInterp.interp_unique

#print axioms LibInterp.len_addP_le
#print axioms LibInterp.len_mulC
#print axioms LibInterp.len_mulLin
#print axioms LibInterp.ev_mulLin
#print axioms LibInterp.len_bas
#print axioms LibInterp.ev_allZ
#print axioms LibInterp.ev_interp_cons
