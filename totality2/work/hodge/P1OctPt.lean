/-
  hodge/P1OctPt.lean — HODGE goal HC-T1c (third piece): every simplex map of the octahedral triangulation of P^1
  (hodge/P1OctMap) has values in P^1: two coordinates, each a constant (hence Cauchy) sequence, and one coordinate
  bounded away from 0. The upper lift (1, q) has first coordinate 1. For the lower lift the second coordinate is
  w = 2|q|² + 2 − 2m; every simplex lies in a closed quadrant (checked by rfl), where m = ε₁ Re q + ε₂ Im q with
  ε₁² = ε₂² = 1 (m_lin, from the vertex values and the affine form of q and m), so
      w − 1 = (m − 1)² + (ε₁ Re q − ε₂ Im q)² ≥ 0,
  and |w|² ≥ 1 at every point of the simplex.
    cauchy_cst, ne_of_nn, aff_lin, ok_lin, chkQ, m_lin, w_bound, sq_bound, pt_two, oct_pt
  Lean 4 core plus hodge/P1OctMap, hodge/QLe, hodge/TriangWLPO.
-/
import hodge.P1OctMap
import hodge.QLe
import hodge.TriangWLPO

namespace P1OctPt
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap TriangPt0 TriangWLPO

theorem cauchy_cst (g : GQ) : CauchyC (cst g) := fun e _ => ⟨0, fun _ _ _ _ => by
  show leQ (gnorm2 (gsub g g)) (mulQ e e)
  rw [gsub_self, gnorm2_zero]
  exact le_zero_of_nn (ratPos.nn_sq e)⟩

/-- |g|² ≥ 1 makes the constant sequence g nonzero in the limit. -/
theorem ne_of_nn (g : GQ) (h : ratPos.nn (subQ (gnorm2 g) (mulQ oneQ oneQ))) : NeZeroC (cst g) :=
  ⟨oneQ, pos1, 0, fun _ _ => QLe.le_of_nn_sub h⟩

/-! ## m is a linear form in q on each quadrant -/

def lin (e1 e2 : Q) (g : GQ) : Q := addQ (mulQ e1 g.1) (mulQ e2 g.2)

theorem aff_lin (e1 e2 : Q) (a0 : GQ) :
    ∀ (as : List GQ) (t : List Q), affQ (lin e1 e2 a0) (as.map (lin e1 e2)) t = lin e1 e2 (affG a0 as t)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, x :: t => by
    show addQ (mulQ x (subQ (lin e1 e2 a) (lin e1 e2 a0))) (affQ (lin e1 e2 a0) (as.map (lin e1 e2)) t) =
      lin e1 e2 (gadd (gscale x (gsub a a0)) (affG a0 as t))
    rw [aff_lin e1 e2 a0 as t]
    generalize affG a0 as t = r
    show ratR.add (ratR.mul x (ratR.add (ratR.add (ratR.mul e1 a.1) (ratR.mul e2 a.2))
        (ratR.neg (ratR.add (ratR.mul e1 a0.1) (ratR.mul e2 a0.2)))))
        (ratR.add (ratR.mul e1 r.1) (ratR.mul e2 r.2)) =
      ratR.add (ratR.mul e1 (ratR.add (ratR.mul x (ratR.add a.1 (ratR.neg a0.1))) r.1))
        (ratR.mul e2 (ratR.add (ratR.mul x (ratR.add a.2 (ratR.neg a0.2))) r.2))
    lib_ring

/-- Signs of the quadrants 0: (+,+), 1: (−,+), 2: (−,−), 3: (+,−). -/
def s1 : Nat → Q
  | 0 => oneQ
  | 1 => negQ oneQ
  | 2 => negQ oneQ
  | _ + 3 => oneQ

def s2 : Nat → Q
  | 0 => oneQ
  | 1 => oneQ
  | 2 => negQ oneQ
  | _ + 3 => negQ oneQ

def okA : Nat → Bool
  | 0 => true
  | 1 => false
  | 2 => false
  | _ + 3 => true

def okB : Nat → Bool
  | 0 => true
  | 1 => true
  | 2 => false
  | _ + 3 => false

def okC : Nat → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | _ + 3 => false

def okD : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => true
  | _ + 3 => true

/-- Vertex v lies in the closed quadrant e. -/
def okQ (e : Nat) : Nat → Bool
  | 0 => okA e
  | 1 => okB e
  | 2 => okC e
  | 3 => okD e
  | _ + 4 => true

theorem l0 (b : Q) : oneQ = addQ (mulQ oneQ oneQ) (mulQ b zeroQ) := by
  show ratR.one = ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul b ratR.zero)
  lib_ring

theorem l1 (a : Q) : oneQ = addQ (mulQ a zeroQ) (mulQ oneQ oneQ) := by
  show ratR.one = ratR.add (ratR.mul a ratR.zero) (ratR.mul ratR.one ratR.one)
  lib_ring

theorem l2 (b : Q) : oneQ = addQ (mulQ (negQ oneQ) (negQ oneQ)) (mulQ b zeroQ) := by
  show ratR.one = ratR.add (ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one)) (ratR.mul b ratR.zero)
  lib_ring

theorem l3 (a : Q) : oneQ = addQ (mulQ a zeroQ) (mulQ (negQ oneQ) (negQ oneQ)) := by
  show ratR.one = ratR.add (ratR.mul a ratR.zero) (ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one))
  lib_ring

theorem l4 (a b : Q) : zeroQ = addQ (mulQ a zeroQ) (mulQ b zeroQ) := by
  show ratR.zero = ratR.add (ratR.mul a ratR.zero) (ratR.mul b ratR.zero)
  lib_ring

theorem ok_lin : ∀ (e v : Nat), okQ e v = true → mv v = lin (s1 e) (s2 e) (qv v)
  | 0, 0, _ => l0 _
  | 1, 0, h => Bool.noConfusion h
  | 2, 0, h => Bool.noConfusion h
  | _ + 3, 0, _ => l0 _
  | 0, 1, _ => l1 _
  | 1, 1, _ => l1 _
  | 2, 1, h => Bool.noConfusion h
  | _ + 3, 1, h => Bool.noConfusion h
  | 0, 2, h => Bool.noConfusion h
  | 1, 2, _ => l2 _
  | 2, 2, _ => l2 _
  | _ + 3, 2, h => Bool.noConfusion h
  | 0, 3, h => Bool.noConfusion h
  | 1, 3, h => Bool.noConfusion h
  | 2, 3, _ => l3 _
  | _ + 3, 3, _ => l3 _
  | _, _ + 4, _ => l4 _ _

theorem sq1 : ∀ e : Nat, mulQ (s1 e) (s1 e) = oneQ
  | 0 => by show ratR.mul ratR.one ratR.one = ratR.one; lib_ring
  | 1 => by show ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one; lib_ring
  | 2 => by show ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one; lib_ring
  | _ + 3 => by show ratR.mul ratR.one ratR.one = ratR.one; lib_ring

theorem sq2 : ∀ e : Nat, mulQ (s2 e) (s2 e) = oneQ
  | 0 => by show ratR.mul ratR.one ratR.one = ratR.one; lib_ring
  | 1 => by show ratR.mul ratR.one ratR.one = ratR.one; lib_ring
  | 2 => by show ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one; lib_ring
  | _ + 3 => by show ratR.mul (ratR.neg ratR.one) (ratR.neg ratR.one) = ratR.one; lib_ring

/-- The first quadrant containing all vertices of s. -/
def quadOf (s : Simp) : Nat :=
  cond (s.all (okQ 0)) 0 (cond (s.all (okQ 1)) 1 (cond (s.all (okQ 2)) 2 3))

theorem chkQ : octK.all (fun s => neNil s && s.all (okQ (quadOf s))) = true := rfl

theorem map_lin (e1 e2 : Q) : ∀ l : List Nat, (∀ v, v ∈ l → mv v = lin e1 e2 (qv v)) →
    l.map mv = (l.map qv).map (lin e1 e2)
  | [], _ => rfl
  | v :: l, h => by
    show mv v :: l.map mv = lin e1 e2 (qv v) :: (l.map qv).map (lin e1 e2)
    rw [h v (List.Mem.head _), map_lin e1 e2 l (fun w hw => h w (List.Mem.tail _ hw))]

/-- **On every simplex m is the linear form of its quadrant in q.** -/
theorem m_lin (s : Simp) (hs : s ∈ octK) (t : List Q) :
    mOf s t = lin (s1 (quadOf s)) (s2 (quadOf s)) (qOf s t) := by
  have h := mem_of_all (fun s => neNil s && s.all (okQ (quadOf s))) chkQ hs
  cases s with
  | nil => exact Bool.noConfusion (and_l h)
  | cons v l =>
    have ha := and_r h
    have hv : mv v = lin (s1 (quadOf (v :: l))) (s2 (quadOf (v :: l))) (qv v) := ok_lin _ v (and_l ha)
    have hl := map_lin (s1 (quadOf (v :: l))) (s2 (quadOf (v :: l))) l
      (fun w hw => ok_lin _ w (mem_of_all _ (and_r ha) hw))
    show affQ (mv v) (l.map mv) t = lin (s1 (quadOf (v :: l))) (s2 (quadOf (v :: l))) (affG (qv v) (l.map qv) t)
    rw [hv, hl]
    exact aff_lin _ _ (qv v) (l.map qv) t

/-! ## The bounds -/

/-- w − 1 = (m − 1)² + (ε₁p − ε₂p')² when ε₁² = ε₂² = 1. -/
theorem w_bound (e1 e2 p p' : Q) (h1 : mulQ e1 e1 = oneQ) (h2 : mulQ e2 e2 = oneQ) :
    ratPos.nn (subQ (subQ (addQ (addQ (gnorm2 (p, p')) (gnorm2 (p, p'))) (addQ oneQ oneQ))
      (addQ (lin e1 e2 (p, p')) (lin e1 e2 (p, p')))) oneQ) := by
  have id : subQ (subQ (addQ (addQ (gnorm2 (p, p')) (gnorm2 (p, p'))) (addQ oneQ oneQ))
      (addQ (lin e1 e2 (p, p')) (lin e1 e2 (p, p')))) oneQ =
      addQ (addQ (mulQ (subQ (lin e1 e2 (p, p')) oneQ) (subQ (lin e1 e2 (p, p')) oneQ))
        (mulQ (subQ (mulQ e1 p) (mulQ e2 p')) (subQ (mulQ e1 p) (mulQ e2 p'))))
        (addQ (mulQ (addQ (mulQ p p) (mulQ p p)) (subQ oneQ (mulQ e1 e1)))
          (mulQ (addQ (mulQ p' p') (mulQ p' p')) (subQ oneQ (mulQ e2 e2)))) := by
    show ratR.add (ratR.add (ratR.add (ratR.add (ratR.add (ratR.mul p p) (ratR.mul p' p'))
        (ratR.add (ratR.mul p p) (ratR.mul p' p'))) (ratR.add ratR.one ratR.one))
        (ratR.neg (ratR.add (ratR.add (ratR.mul e1 p) (ratR.mul e2 p')) (ratR.add (ratR.mul e1 p) (ratR.mul e2 p')))))
        (ratR.neg ratR.one) =
      ratR.add (ratR.add (ratR.mul (ratR.add (ratR.add (ratR.mul e1 p) (ratR.mul e2 p')) (ratR.neg ratR.one))
          (ratR.add (ratR.add (ratR.mul e1 p) (ratR.mul e2 p')) (ratR.neg ratR.one)))
        (ratR.mul (ratR.add (ratR.mul e1 p) (ratR.neg (ratR.mul e2 p')))
          (ratR.add (ratR.mul e1 p) (ratR.neg (ratR.mul e2 p')))))
        (ratR.add (ratR.mul (ratR.add (ratR.mul p p) (ratR.mul p p)) (ratR.add ratR.one (ratR.neg (ratR.mul e1 e1))))
          (ratR.mul (ratR.add (ratR.mul p' p') (ratR.mul p' p')) (ratR.add ratR.one (ratR.neg (ratR.mul e2 e2)))))
    lib_ring
  rw [id, h1, h2]
  have z : ∀ A B : Q, addQ (addQ A B) (addQ (mulQ (addQ (mulQ p p) (mulQ p p)) (subQ oneQ oneQ))
      (mulQ (addQ (mulQ p' p') (mulQ p' p')) (subQ oneQ oneQ))) = addQ A B := fun A B => by
    show ratR.add (ratR.add A B) (ratR.add (ratR.mul (ratR.add (ratR.mul p p) (ratR.mul p p))
        (ratR.add ratR.one (ratR.neg ratR.one)))
      (ratR.mul (ratR.add (ratR.mul p' p') (ratR.mul p' p')) (ratR.add ratR.one (ratR.neg ratR.one)))) =
      ratR.add A B
    lib_ring
  rw [z]
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- w − 1 ≥ 0 gives |(w, 0)|² − 1 ≥ 0. -/
theorem sq_bound (w : Q) (h : ratPos.nn (subQ w oneQ)) : ratPos.nn (subQ (gnorm2 (w, zeroQ)) (mulQ oneQ oneQ)) := by
  have id : subQ (gnorm2 (w, zeroQ)) (mulQ oneQ oneQ) =
      addQ (mulQ (subQ w oneQ) (subQ w oneQ)) (mulQ (addQ oneQ oneQ) (subQ w oneQ)) := by
    show ratR.add (ratR.add (ratR.mul w w) (ratR.mul ratR.zero ratR.zero)) (ratR.neg (ratR.mul ratR.one ratR.one)) =
      ratR.add (ratR.mul (ratR.add w (ratR.neg ratR.one)) (ratR.add w (ratR.neg ratR.one)))
        (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add w (ratR.neg ratR.one)))
    lib_ring
  rw [id]
  have n1 : ratPos.nn oneQ := by
    have e : oneQ = mulQ oneQ oneQ := by show ratR.one = ratR.mul ratR.one ratR.one; lib_ring
    rw [e]
    exact ratPos.nn_sq _
  exact ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_mul _ _ (ratPos.nn_add _ _ n1 n1) h)

theorem one_bound : ratPos.nn (subQ (gnorm2 (oneQ, zeroQ)) (mulQ oneQ oneQ)) := by
  have e : subQ (gnorm2 (oneQ, zeroQ)) (mulQ oneQ oneQ) = mulQ zeroQ zeroQ := by
    show ratR.add (ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero))
      (ratR.neg (ratR.mul ratR.one ratR.one)) = ratR.mul ratR.zero ratR.zero
    lib_ring
  rw [e]
  exact ratPos.nn_sq _

/-- A two-coordinate constant vector with one coordinate bounded away from 0 is a point of P^1. -/
theorem pt_two (a b : GQ) (h : NeZeroC (cst a) ∨ NeZeroC (cst b)) : PtX 1 [] ([a, b].map cst) := by
  refine ⟨rfl, fun c hc => ?_, ?_, fun f hf => nomatch hf⟩
  · cases hc with
    | head => exact cauchy_cst a
    | tail _ h =>
      cases h with
      | head => exact cauchy_cst b
      | tail _ h => exact nomatch h
  · cases h with
    | inl h => exact ⟨cst a, List.Mem.head _, h⟩
    | inr h => exact ⟨cst b, List.Mem.tail _ (List.Mem.head _), h⟩

/-- **Every simplex map of the octahedral triangulation takes values in P^1.** -/
theorem oct_pt (s : Simp) (hs : s ∈ octK) (t : List Q) : PtX 1 [] (sigMap s t) := by
  unfold sigMap
  cases south s with
  | false => exact pt_two _ _ (Or.inl (ne_of_nn _ one_bound))
  | true =>
    refine pt_two _ _ (Or.inr (ne_of_nn _ (sq_bound _ ?_)))
    show ratPos.nn (subQ (subQ (addQ (addQ (gnorm2 (qOf s t)) (gnorm2 (qOf s t))) (addQ oneQ oneQ))
      (addQ (mOf s t) (mOf s t))) oneQ)
    rw [m_lin s hs t]
    generalize qOf s t = q
    obtain ⟨p, p'⟩ := q
    exact w_bound _ _ p p' (sq1 _) (sq2 _)

end P1OctPt

#print axioms P1OctPt.cauchy_cst
#print axioms P1OctPt.ne_of_nn
#print axioms P1OctPt.aff_lin
#print axioms P1OctPt.ok_lin
#print axioms P1OctPt.sq1
#print axioms P1OctPt.sq2
#print axioms P1OctPt.chkQ
#print axioms P1OctPt.map_lin
#print axioms P1OctPt.m_lin
#print axioms P1OctPt.w_bound
#print axioms P1OctPt.sq_bound
#print axioms P1OctPt.one_bound
#print axioms P1OctPt.pt_two
#print axioms P1OctPt.oct_pt
