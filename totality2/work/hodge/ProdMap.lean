/-
  hodge/ProdMap.lean — HODGE goal HC-T1d-2b (the simplex maps of P^1 x P^1 and their values): on a simplex c of the
  product complex hodge/ProdOct.prodK (a chain of encoded vertices 6 v + w) with coordinates t, the map is the Segre
  point (hodge/SegreP) of the octahedral lifts (hodge/P1OctMap.sigMap) of the two projected vertex lists
  c.map p1 and c.map p2 (with repetitions; the affine combination is the projected point). Every such map takes
  values in the Segre quadric of P^3: the proof of hodge/P1OctPt.oct_pt only uses the quadrant check of the vertex
  list, which holds for both projections of all 2500 chains (rfl in 26 pieces).
    p1, p2, okS, okP           projections and the checks
    m_lin', pt_ok              hodge/P1OctPt.m_lin and oct_pt for any vertex list passing the check
    hdC, tlC, two_of           a list of length 2 is [hd, hd of tl]
    prodSig                    the product simplex map
    prod_pt                    values in the quadric for one chain
    pk0 .. pk25, chunkP        the checks
    prod_vals                  every simplex map of the product takes values in the quadric z0 z3 = z1 z2
  Lean 4 core plus hodge/ProdOct, hodge/SegreP, hodge/P1OctPt. Proofs by hand.
-/
import hodge.ProdOct
import hodge.SegreP
import hodge.P1OctPt

namespace ProdMap
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt ProdOct SegreP

/-- The first and second factor of an encoded vertex 6 v + w. -/
def p1 (e : Nat) : Nat := e / 6
def p2 (e : Nat) : Nat := e % 6

/-- The quadrant check of hodge/P1OctPt for a vertex list. -/
def okS (s : Simp) : Bool := neNil s && s.all (okQ (quadOf s))

/-- Both projections of a chain pass the check. -/
def okP (c : Simp) : Bool := okS (c.map p1) && okS (c.map p2)

theorem m_lin' (s : Simp) (h : okS s = true) (t : List Q) :
    mOf s t = lin (s1 (quadOf s)) (s2 (quadOf s)) (qOf s t) := by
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

/-- **The octahedral lift of any vertex list passing the check takes values in P^1.** -/
theorem pt_ok (s : Simp) (hs : okS s = true) (t : List Q) : PtX 1 [] (sigMap s t) := by
  unfold sigMap
  cases south s with
  | false => exact pt_two _ _ (Or.inl (ne_of_nn _ one_bound))
  | true =>
    refine pt_two _ _ (Or.inr (ne_of_nn _ (sq_bound _ ?_)))
    show ratPos.nn (subQ (subQ (addQ (addQ (gnorm2 (qOf s t)) (gnorm2 (qOf s t))) (addQ oneQ oneQ))
      (addQ (mOf s t) (mOf s t))) oneQ)
    rw [m_lin' s hs t]
    generalize qOf s t = q
    obtain ⟨p, p'⟩ := q
    exact w_bound _ _ p p' (sq1 _) (sq2 _)

def hdC (l : List CR) : CR :=
  match l with
  | [] => zeroC
  | x :: _ => x

def tlC (l : List CR) : List CR :=
  match l with
  | [] => []
  | _ :: r => r

theorem two_of : ∀ (l : List CR), l.length = 2 → l = [hdC l, hdC (tlC l)]
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], _ => rfl
  | _ :: _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))

/-- **The product simplex map: the Segre point of the two lifts.** -/
def prodSig (c : Simp) (t : List Q) : CVec :=
  segre (hdC (sigMap (c.map p1) t)) (hdC (tlC (sigMap (c.map p1) t)))
    (hdC (sigMap (c.map p2) t)) (hdC (tlC (sigMap (c.map p2) t)))

/-- **Values in the quadric for one chain.** -/
theorem prod_pt (c : Simp) (h : okP c = true) (t : List Q) : PtX 3 [segQ] (prodSig c t) := by
  have h1 := pt_ok _ (and_l h) t
  have h2 := pt_ok _ (and_r h) t
  have e1 := two_of _ h1.1
  have e2 := two_of _ h2.1
  rw [e1] at h1
  rw [e2] at h2
  exact seg_pt _ _ _ _ h1 h2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk0 : (F [0, 1, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk1 : (F [1, 2, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk2 : (F [2, 3, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk3 : (F [0, 3, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk4 : (F [0, 1, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk5 : (F [1, 2, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk6 : (F [2, 3, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk7 : (F [0, 3, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk8 : (F [0, 1]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk9 : (F [1, 2]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk10 : (F [2, 3]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk11 : (F [0, 3]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk12 : (F [0, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk13 : (F [1, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk14 : (F [2, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk15 : (F [3, 4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk16 : (F [0, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk17 : (F [1, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk18 : (F [2, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk19 : (F [3, 5]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk20 : (F [0]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk21 : (F [1]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk22 : (F [2]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk23 : (F [3]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk24 : (F [4]).all okP = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pk25 : (F [5]).all okP = true := rfl

theorem chunkP : ∀ s, s ∈ octK → (F s).all okP = true
  | _, List.Mem.head _ => pk0
  | _, List.Mem.tail _ (List.Mem.head _) => pk1
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)) => pk2
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) => pk3
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) => pk4
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) => pk5
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) => pk6
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) => pk7
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) => pk8
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) => pk9
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) => pk10
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) => pk11
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) => pk12
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) => pk13
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) => pk14
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) => pk15
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) => pk16
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) => pk17
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) => pk18
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) => pk19
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) => pk20
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) => pk21
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) => pk22
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) => pk23
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) => pk24
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) => pk25

/-- **Every simplex map of the product takes values in the Segre quadric.** -/
theorem prod_vals (c : Simp) (hc : c ∈ prodK) (t : List Q) : PtX 3 [segQ] (prodSig c t) :=
  match mem_fm F hc with
  | ⟨y, hy, hx⟩ => prod_pt c (mem_of_all okP (chunkP y hy) hx) t

end ProdMap

#print axioms ProdMap.m_lin'
#print axioms ProdMap.pt_ok
#print axioms ProdMap.two_of
#print axioms ProdMap.prod_pt
#print axioms ProdMap.chunkP
#print axioms ProdMap.prod_vals
