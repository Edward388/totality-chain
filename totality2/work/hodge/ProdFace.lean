/-
  hodge/ProdFace.lean — HODGE goal HC-T1d-2c-7a (the face clause of the product triangulation of P^1 x P^1): for every
  simplex c of hodge/ProdOct.prodK, every face index i and every u in the face simplex, the product map of the face at u
  and the product map of c at faceIncl i u (hodge/ProdSmooth.prodSS) span the same line in C^4.
  The product map is the Segre point of the two octahedral lifts of the projected vertex lists (hodge/ProdMap). For each
  factor the face lift and the lift at faceIncl i u have vanishing 2 x 2 minor (the proof of hodge/P1OctFace.oct_face,
  which only uses the equator check of the vertex list; it holds for both projections of all 2500 chains, rfl in 26
  pieces). Products of two such pairs have all sixteen 2 x 2 minors zero (minor_g over any commutative ring, used for the
  Gaussian rationals gR), so the Segre points span the same line.
    gR                       the Gaussian rationals as a commutative ring
    self_g, neg_g, minor_g   the minor identities
    fold4, ang4, mn, seg_ang 4-vectors with vanishing minors make angle 0
    same_seg                 Segre points of pairs with vanishing minors span the same line
    pr, pa, pb, pr_eq, sig_eq the lift as a pair
    chkE, face_minor         the face minor of one factor
    map_erase, okE, ek0 .. ek25, chunkE, prod_E   the checks
    prod_face                the face clause
  Lean 4 core plus hodge/ProdSmooth, hodge/P1OctFace. Proofs by hand.
-/
import hodge.ProdSmooth
import hodge.P1OctFace

namespace ProdFace
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctPt TriangPt0 TriangWLPO P1OctFace ProdOct ProdMap SegreP LibRing DetChain

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-! ## The Gaussian rationals as a commutative ring -/

theorem pair_eq {x1 x2 y1 y2 : Q} (h1 : x1 = y1) (h2 : x2 = y2) : (x1, x2) = (y1, y2) := by rw [h1, h2]

theorem g_add_assoc (a b c : GQ) : gadd (gadd a b) c = gadd a (gadd b c) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  exact pair_eq (by show A (A a1 b1) c1 = A a1 (A b1 c1); lib_ring) (by show A (A a2 b2) c2 = A a2 (A b2 c2); lib_ring)

theorem g_add_comm (a b : GQ) : gadd a b = gadd b a := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  exact pair_eq (by show A a1 b1 = A b1 a1; lib_ring) (by show A a2 b2 = A b2 a2; lib_ring)

theorem g_zero_add (a : GQ) : gadd gzero a = a := by
  obtain ⟨a1, a2⟩ := a
  exact pair_eq (by show A ratR.zero a1 = a1; lib_ring) (by show A ratR.zero a2 = a2; lib_ring)

theorem g_add_neg (a : GQ) : gadd a (gneg a) = gzero := by
  obtain ⟨a1, a2⟩ := a
  exact pair_eq (by show A a1 (N a1) = ratR.zero; lib_ring) (by show A a2 (N a2) = ratR.zero; lib_ring)

theorem g_mul_assoc (a b c : GQ) : gmul (gmul a b) c = gmul a (gmul b c) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  exact pair_eq
    (by
      show A (M (A (M a1 b1) (N (M a2 b2))) c1) (N (M (A (M a1 b2) (M a2 b1)) c2))
        = A (M a1 (A (M b1 c1) (N (M b2 c2)))) (N (M a2 (A (M b1 c2) (M b2 c1))))
      lib_ring)
    (by
      show A (M (A (M a1 b1) (N (M a2 b2))) c2) (M (A (M a1 b2) (M a2 b1)) c1)
        = A (M a1 (A (M b1 c2) (M b2 c1))) (M a2 (A (M b1 c1) (N (M b2 c2))))
      lib_ring)

theorem g_mul_comm (a b : GQ) : gmul a b = gmul b a := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  exact pair_eq (by show A (M a1 b1) (N (M a2 b2)) = A (M b1 a1) (N (M b2 a2)); lib_ring)
    (by show A (M a1 b2) (M a2 b1) = A (M b1 a2) (M b2 a1); lib_ring)

theorem g_one_mul (a : GQ) : gmul gone a = a := by
  obtain ⟨a1, a2⟩ := a
  exact pair_eq (by show A (M ratR.one a1) (N (M ratR.zero a2)) = a1; lib_ring)
    (by show A (M ratR.one a2) (M ratR.zero a1) = a2; lib_ring)

theorem g_distrib (a b c : GQ) : gmul a (gadd b c) = gadd (gmul a b) (gmul a c) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  exact pair_eq
    (by
      show A (M a1 (A b1 c1)) (N (M a2 (A b2 c2))) = A (A (M a1 b1) (N (M a2 b2))) (A (M a1 c1) (N (M a2 c2)))
      lib_ring)
    (by
      show A (M a1 (A b2 c2)) (M a2 (A b1 c1)) = A (A (M a1 b2) (M a2 b1)) (A (M a1 c2) (M a2 c1))
      lib_ring)

/-- **The Gaussian rationals as a commutative ring.** -/
def gR : CRing GQ where
  add := gadd
  mul := gmul
  neg := gneg
  zero := gzero
  one := gone
  add_assoc := g_add_assoc
  add_comm := g_add_comm
  zero_add := g_zero_add
  add_neg := g_add_neg
  mul_assoc := g_mul_assoc
  mul_comm := g_mul_comm
  one_mul := g_one_mul
  distrib := g_distrib

/-! ## Minors of Segre points -/

theorem self_g {R : Type} (K : CRing R) (x x' : R) : K.add (K.mul x x') (K.neg (K.mul x x')) = K.zero := by
  lib_ring

theorem neg_g {R : Type} (K : CRing R) (p q : R) (h : K.add p (K.neg q) = K.zero) : K.add q (K.neg p) = K.zero := by
  have k : K.add q (K.neg p) = K.neg (K.add p (K.neg q)) := by lib_ring
  rw [k, h]
  lib_ring

/-- **The minor of two Segre points: a combination of the minors of the factors.** -/
theorem minor_g {R : Type} (K : CRing R) (xi xk xi' xk' yj yl yj' yl' : R)
    (hx : K.add (K.mul xi xk') (K.neg (K.mul xk xi')) = K.zero)
    (hy : K.add (K.mul yj yl') (K.neg (K.mul yl yj')) = K.zero) :
    K.add (K.mul (K.mul xi yj) (K.mul xk' yl')) (K.neg (K.mul (K.mul xk yl) (K.mul xi' yj'))) = K.zero := by
  have k : K.add (K.mul (K.mul xi yj) (K.mul xk' yl')) (K.neg (K.mul (K.mul xk yl) (K.mul xi' yj')))
      = K.add (K.mul (K.mul yj yl') (K.add (K.mul xi xk') (K.neg (K.mul xk xi'))))
          (K.mul (K.mul xk xi') (K.add (K.mul yj yl') (K.neg (K.mul yl yj')))) := by
    lib_ring
  rw [k, hx, hy]
  lib_ring

theorem no4 (p : Nat) : ¬ (p + 4 < 4) := fun h =>
  Nat.not_succ_le_zero p (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
    (Nat.le_of_succ_le_succ h))))

theorem mn (a b c d a' b' c' d' : GQ) (hX : gsub (gmul a b') (gmul b a') = gzero)
    (hY : gsub (gmul c d') (gmul d c') = gzero) :
    ∀ p q, p < 4 → q < 4 → gsub (gmul (nthD [gmul a c, gmul a d, gmul b c, gmul b d] p gzero) (nthD [gmul a' c', gmul a' d', gmul b' c', gmul b' d'] q gzero)) (gmul (nthD [gmul a c, gmul a d, gmul b c, gmul b d] q gzero) (nthD [gmul a' c', gmul a' d', gmul b' c', gmul b' d'] p gzero)) = gzero
  | 0, 0, _, _ => minor_g gR a a a' a' c c c' c' (self_g gR a a') (self_g gR c c')
  | 0, 1, _, _ => minor_g gR a a a' a' c d c' d' (self_g gR a a') hY
  | 0, 2, _, _ => minor_g gR a b a' b' c c c' c' hX (self_g gR c c')
  | 0, 3, _, _ => minor_g gR a b a' b' c d c' d' hX hY
  | 1, 0, _, _ => minor_g gR a a a' a' d c d' c' (self_g gR a a') (neg_g gR _ _ hY)
  | 1, 1, _, _ => minor_g gR a a a' a' d d d' d' (self_g gR a a') (self_g gR d d')
  | 1, 2, _, _ => minor_g gR a b a' b' d c d' c' hX (neg_g gR _ _ hY)
  | 1, 3, _, _ => minor_g gR a b a' b' d d d' d' hX (self_g gR d d')
  | 2, 0, _, _ => minor_g gR b a b' a' c c c' c' (neg_g gR _ _ hX) (self_g gR c c')
  | 2, 1, _, _ => minor_g gR b a b' a' c d c' d' (neg_g gR _ _ hX) hY
  | 2, 2, _, _ => minor_g gR b b b' b' c c c' c' (self_g gR b b') (self_g gR c c')
  | 2, 3, _, _ => minor_g gR b b b' b' c d c' d' (self_g gR b b') hY
  | 3, 0, _, _ => minor_g gR b a b' a' d c d' c' (neg_g gR _ _ hX) (neg_g gR _ _ hY)
  | 3, 1, _, _ => minor_g gR b a b' a' d d d' d' (neg_g gR _ _ hX) (self_g gR d d')
  | 3, 2, _, _ => minor_g gR b b b' b' d c d' c' (self_g gR b b') (neg_g gR _ _ hY)
  | 3, 3, _, _ => minor_g gR b b b' b' d d d' d' (self_g gR b b') (self_g gR d d')
  | p + 4, _, hp, _ => absurd hp (no4 p)
  | 0, q + 4, _, hq => absurd hq (no4 q)
  | 1, q + 4, _, hq => absurd hq (no4 q)
  | 2, q + 4, _, hq => absurd hq (no4 q)
  | 3, q + 4, _, hq => absurd hq (no4 q)

theorem fold4 {β : Type} (f : β → Nat → β) (h : ∀ s a, a < 4 → f s a = s) (s : β) : [0, 1, 2, 3].foldl f s = s := by
  show f (f (f (f s 0) 1) 2) 3 = s
  rw [h s 0 (Nat.zero_lt_succ 3), h s 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 2)),
    h s 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))), h s 3 (Nat.lt_succ_self 3)]

theorem sum4_nn (x0 x1 x2 x3 : GQ) : ratPos.nn (sumQL ([x0, x1, x2, x3].map gnorm2)) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ratPos.nn_zero (P1OctFace.gn_nn x0))
    (P1OctFace.gn_nn x1)) (P1OctFace.gn_nn x2)) (P1OctFace.gn_nn x3)

/-- **Four-vectors with all minors zero make angle 0.** -/
theorem ang4 (z0 z1 z2 z3 w0 w1 w2 w3 : GQ) (e : Q)
    (h : ∀ a b, a < 4 → b < 4 → gsub (gmul (nthD [z0, z1, z2, z3] a gzero) (nthD [w0, w1, w2, w3] b gzero)) (gmul (nthD [z0, z1, z2, z3] b gzero) (nthD [w0, w1, w2, w3] a gzero)) = gzero) :
    AngleLeN [z0, z1, z2, z3] [w0, w1, w2, w3] e := by
  have r4 : List.range ([z0, z1, z2, z3]).length = [0, 1, 2, 3] := rfl
  show leQ ((List.range ([z0, z1, z2, z3]).length).foldl (fun s a => (List.range ([z0, z1, z2, z3]).length).foldl (fun s' b =>
      addQ s' (gnorm2 (gsub (gmul (nthD [z0, z1, z2, z3] a gzero) (nthD [w0, w1, w2, w3] b gzero)) (gmul (nthD [z0, z1, z2, z3] b gzero) (nthD [w0, w1, w2, w3] a gzero))))) s) zeroQ)
    (mulQ (mulQ e e) (mulQ (sumQL ([z0, z1, z2, z3].map gnorm2)) (sumQL ([w0, w1, w2, w3].map gnorm2))))
  rw [r4]
  have key := fold4 (fun s a => [0, 1, 2, 3].foldl (fun s' b => addQ s' (gnorm2 (gsub (gmul (nthD [z0, z1, z2, z3] a gzero) (nthD [w0, w1, w2, w3] b gzero)) (gmul (nthD [z0, z1, z2, z3] b gzero) (nthD [w0, w1, w2, w3] a gzero))))) s) (fun s a ha => fold4 _ (fun s' b hb => by
      show addQ s' (gnorm2 (gsub (gmul (nthD [z0, z1, z2, z3] a gzero) (nthD [w0, w1, w2, w3] b gzero)) (gmul (nthD [z0, z1, z2, z3] b gzero) (nthD [w0, w1, w2, w3] a gzero)))) = s'
      rw [h a b ha hb, gnorm2_zero]
      show A s' ratR.zero = s'
      lib_ring) s) zeroQ
  rw [key]
  exact le_zero_of_nn (ratPos.nn_mul _ _ (ratPos.nn_sq e) (ratPos.nn_mul _ _ (sum4_nn z0 z1 z2 z3) (sum4_nn w0 w1 w2 w3)))

theorem seg_ang (a b c d a' b' c' d' : GQ) (hX : gsub (gmul a b') (gmul b a') = gzero)
    (hY : gsub (gmul c d') (gmul d c') = gzero) (e : Q) : AngleLeN [gmul a c, gmul a d, gmul b c, gmul b d] [gmul a' c', gmul a' d', gmul b' c', gmul b' d'] e :=
  ang4 _ _ _ _ _ _ _ _ e (mn a b c d a' b' c' d' hX hY)

/-- **Segre points of pairs with vanishing minors span the same line.** -/
theorem same_seg (a b c d a' b' c' d' : GQ) (hX : gsub (gmul a b') (gmul b a') = gzero)
    (hY : gsub (gmul c d') (gmul d c') = gzero) :
    SameLine (segre (cst a) (cst b) (cst c) (cst d)) (segre (cst a') (cst b') (cst c') (cst d')) :=
  fun _ _ => ⟨0, fun _ _ => seg_ang a b c d a' b' c' d' hX hY _⟩

/-! ## One factor -/

def pr (s : Simp) (t : List Q) : List GQ := cond (south s) (loL (qOf s t) (mOf s t)) (upL (qOf s t) (mOf s t))
def pa (s : Simp) (t : List Q) : GQ := nthD (pr s t) 0 gzero
def pb (s : Simp) (t : List Q) : GQ := nthD (pr s t) 1 gzero

theorem pr_eq (s : Simp) (t : List Q) : pr s t = [pa s t, pb s t] := by
  unfold pa pb pr
  cases _h : south s with
  | true => rfl
  | false => rfl

theorem sig_eq (s : Simp) (t : List Q) : sigMap s t = [pa s t, pb s t].map cst := by
  show (pr s t).map cst = [pa s t, pb s t].map cst
  rw [pr_eq]

/-- The equator check: a list containing the south pole has no north pole. -/
def chkE (s : Simp) : Bool := !south s || s.all (fun v => Nat.beq v 5 || Nat.blt v 4)

/-- **The face minor of one factor.** -/
theorem face_minor (s : Simp) (hE : chkE s = true) (u : List Q) (i : Nat) (hl : s.length = u.length + 2)
    (hi : i < s.length) :
    gsub (gmul (pa (eraseAt s i) u) (pb s (faceIncl i u))) (gmul (pb (eraseAt s i) u) (pa s (faceIncl i u))) = gzero := by
  have hm := m_face s u i hl hi
  have hq := q_face s u i hl hi
  unfold pa pb pr
  rw [hm, hq]
  cases hF : south (eraseAt s i) with
  | true =>
    rw [south_erase s i hF]
    exact gcomm _ _
  | false =>
    cases hS : south s with
    | false => exact gcomm _ _
    | true =>
      have hE' : (!south s || s.all (fun v => Nat.beq v 5 || Nat.blt v 4)) = true := hE
      rw [hS] at hE'
      have hall : s.all (fun v => Nat.beq v 5 || Nat.blt v 4) = true := hE'
      have h4 : ∀ v, v ∈ eraseAt s i → Nat.blt v 4 = true := fun v hv => by
        have hv5 := south_mem _ hF v hv
        have hb := mem_of_all _ hall (mem_erase s i v hv)
        rw [hv5] at hb
        exact hb
      have he := len_erase s i hi
      have m1 : mOf (eraseAt s i) u = oneQ := by
        cases hE : eraseAt s i with
        | nil => rw [hE] at he; rw [hl] at he; exact Nat.noConfusion (Nat.succ.inj he)
        | cons w r =>
          rw [hE] at he h4
          have hr : r.length = u.length := Nat.succ.inj (Nat.succ.inj (he.trans hl))
          show val mv (w :: r) u = oneQ
          rw [val_bev mv w r u hr, bev_ones _ _ (fun y hy => by
              obtain ⟨v, hv, e⟩ := mem_map_ex mv (w :: r) y hy
              rw [e]; exact mv_eq v (h4 v hv))
            (by show (r.map mv).length + 1 = u.length + 1; rw [P1OctFace.len_map, hr]), sum_bary]
      rw [m1]
      generalize qOf (eraseAt s i) u = q
      obtain ⟨p, p'⟩ := q
      exact equator p p'

/-! ## The checks over the product complex -/

theorem map_erase {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat), (eraseAt l i).map f = eraseAt (l.map f) i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by
    show f a :: (eraseAt l i).map f = f a :: eraseAt (l.map f) i
    rw [map_erase f l i]

def okE (c : Simp) : Bool := chkE (c.map p1) && chkE (c.map p2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek0 : (F [0, 1, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek1 : (F [1, 2, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek2 : (F [2, 3, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek3 : (F [0, 3, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek4 : (F [0, 1, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek5 : (F [1, 2, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek6 : (F [2, 3, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek7 : (F [0, 3, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek8 : (F [0, 1]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek9 : (F [1, 2]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek10 : (F [2, 3]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek11 : (F [0, 3]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek12 : (F [0, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek13 : (F [1, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek14 : (F [2, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek15 : (F [3, 4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek16 : (F [0, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek17 : (F [1, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek18 : (F [2, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek19 : (F [3, 5]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek20 : (F [0]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek21 : (F [1]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek22 : (F [2]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek23 : (F [3]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek24 : (F [4]).all okE = true := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem ek25 : (F [5]).all okE = true := rfl

theorem chunkE : ∀ s, s ∈ octK → (F s).all okE = true
  | _, List.Mem.head _ => ek0
  | _, List.Mem.tail _ (List.Mem.head _) => ek1
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)) => ek2
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) => ek3
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) => ek4
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) => ek5
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) => ek6
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) => ek7
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) => ek8
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) => ek9
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) => ek10
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) => ek11
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) => ek12
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) => ek13
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) => ek14
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) => ek15
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) => ek16
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) => ek17
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) => ek18
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) => ek19
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) => ek20
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) => ek21
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) => ek22
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) => ek23
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) => ek24
  | _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) => ek25


theorem prod_E (c : Simp) (hc : c ∈ prodK) : okE c = true :=
  match mem_fm F hc with
  | ⟨y, hy, hx⟩ => mem_of_all okE (chunkE y hy) hx

/-! ## The face clause -/

/-- **The face clause of the product triangulation of P^1 x P^1.** -/
theorem prod_face (c : Simp) (hc : c ∈ prodK) (h2 : 2 ≤ c.length) (i : Nat) (hi : i < c.length) (u : List Q)
    (hu : InSimplex ((ProdSmooth.prodSS c).d - 1) u) :
    SameLine ((ProdSmooth.prodSS (eraseAt c i)).map u) ((ProdSmooth.prodSS c).map (faceIncl i u)) := by
  have hl : c.length = u.length + 2 := by
    cases c with
    | nil => exact (Nat.not_succ_le_zero 1 h2).elim
    | cons a c' =>
      cases c' with
      | nil => exact (Nat.not_succ_le_self 1 h2).elim
      | cons b r => exact congrArg (fun k => k + 2) hu.1.symm
  have hE := prod_E c hc
  have e1 : chkE (c.map p1) = true := and_l hE
  have e2 : chkE (c.map p2) = true := and_r hE
  have l1 : (c.map p1).length = u.length + 2 := (P1OctFace.len_map p1 c).trans hl
  have l2 : (c.map p2).length = u.length + 2 := (P1OctFace.len_map p2 c).trans hl
  have i1 : i < (c.map p1).length := by rw [P1OctFace.len_map]; exact hi
  have i2 : i < (c.map p2).length := by rw [P1OctFace.len_map]; exact hi
  show SameLine (prodSig (eraseAt c i) u) (prodSig c (faceIncl i u))
  unfold prodSig
  rw [map_erase p1 c i, map_erase p2 c i, sig_eq (eraseAt (c.map p1) i) u, sig_eq (c.map p1) (faceIncl i u),
    sig_eq (eraseAt (c.map p2) i) u, sig_eq (c.map p2) (faceIncl i u)]
  exact same_seg _ _ _ _ _ _ _ _ (face_minor _ e1 u i l1 i1) (face_minor _ e2 u i l2 i2)

end ProdFace

#print axioms ProdFace.gR
#print axioms ProdFace.minor_g
#print axioms ProdFace.mn
#print axioms ProdFace.ang4
#print axioms ProdFace.same_seg
#print axioms ProdFace.pr_eq
#print axioms ProdFace.sig_eq
#print axioms ProdFace.face_minor
#print axioms ProdFace.map_erase
#print axioms ProdFace.chunkE
#print axioms ProdFace.prod_E
#print axioms ProdFace.prod_face
