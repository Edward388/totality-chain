/-
  lib/AWEZ.lean — T46 shared library: Alexander–Whitney after Eilenberg–Zilber is the identity on normalized
  cochains (agent1 SC S4e, Künneth). Vertices of X × Y are pr x y with projections p1, p2. A shuffle w walks from
  (a_0, b_0) to (a_p, b_q): a step true advances in a, a step false advances in b (walk). For normalized φ:
    walk_front_id, walk_back_id      along the identity shuffle the front face projects to a, the back face to b
    aw_id                            (φ × ψ)(walk (idw p q)) = φ(a) ψ(b)
    front_deg, aw_other              along any other shuffle the front face projects to a degenerate simplex
    aw_ez                            Σ_(w shuffle) c(w) (φ × ψ)(walk w) = c(idw) φ(a) ψ(b)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormCochain
import lib.ShufPath

namespace LibAWEZ
open DetChain LibRing LibSum SimpCup SimpCob LibSimpCochainMap LibCrossProd LibNormCochain LibShufPath

/-- the simplex of X × Y along the lattice path w from (a_0, b_0). -/
def walk (pr : Nat → Nat → Nat) : List Nat → List Nat → List Bool → List Nat
  | [], _, _ => []
  | _ :: _, [], _ => []
  | x :: _, y :: _, [] => [pr x y]
  | x :: a, y :: b, true :: w => pr x y :: walk pr a (y :: b) w
  | x :: a, y :: b, false :: w => pr x y :: walk pr (x :: a) b w

theorem walk_head (pr : Nat → Nat → Nat) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) :
    ∀ w : List Bool, ∃ t, walk pr (x :: a) (y :: b) w = pr x y :: t
  | [] => ⟨[], rfl⟩
  | true :: _ => ⟨_, rfl⟩
  | false :: _ => ⟨_, rfl⟩

variable (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat) (hp1 : ∀ x y, p1 (pr x y) = x) (hp2 : ∀ x y, p2 (pr x y) = y)

include hp1 in
theorem walk_front_id : ∀ (p : Nat) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (q : Nat), a.length = p →
    ((walk pr (x :: a) (y :: b) (idw p q)).take (p + 1)).map p1 = x :: a
  | 0, x, [], y, b, q, _ => by
    obtain ⟨t, ht⟩ := walk_head pr x [] y b (falses q)
    show ((walk pr [x] (y :: b) (falses q)).take 1).map p1 = [x]
    rw [ht]
    show [p1 (pr x y)] = [x]
    rw [hp1]
  | 0, _, _ :: _, _, _, _, h => nomatch h
  | _ + 1, _, [], _, _, _, h => nomatch h
  | p + 1, x, x' :: a, y, b, q, h => by
    show p1 (pr x y) :: ((walk pr (x' :: a) (y :: b) (idw p q)).take (p + 1)).map p1 = x :: x' :: a
    rw [hp1, walk_front_id p x' a y b q (Nat.succ.inj h)]

include hp2 in
theorem walk_back_falses (x : Nat) : ∀ (q : Nat) (y : Nat) (b : List Nat), b.length = q →
    (walk pr [x] (y :: b) (falses q)).map p2 = y :: b
  | 0, y, [], _ => by
    show [p2 (pr x y)] = [y]
    rw [hp2]
  | 0, _, _ :: _, h => nomatch h
  | _ + 1, _, [], h => nomatch h
  | q + 1, y, y' :: b, h => by
    show p2 (pr x y) :: (walk pr [x] (y' :: b) (falses q)).map p2 = y :: y' :: b
    rw [hp2, walk_back_falses x q y' b (Nat.succ.inj h)]

include hp2 in
theorem walk_back_id : ∀ (p : Nat) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (q : Nat), a.length = p →
    b.length = q → ((walk pr (x :: a) (y :: b) (idw p q)).drop p).map p2 = y :: b
  | 0, x, [], y, b, q, _, hb => walk_back_falses pr p2 hp2 x q y b hb
  | 0, _, _ :: _, _, _, _, h, _ => nomatch h
  | _ + 1, _, [], _, _, _, h, _ => nomatch h
  | p + 1, _, x' :: a, y, b, q, h, hb => walk_back_id p x' a y b q (Nat.succ.inj h) hb

variable {R : Type} (K : CRing R)

include hp1 hp2 in
/-- along the identity shuffle, the cross product gives φ(a) ψ(b). -/
theorem aw_id (p q : Nat) (φ ψ : List Nat → R) (x : Nat) (a : List Nat) (y : Nat) (b : List Nat)
    (ha : a.length = p) (hb : b.length = q) :
    cross K p1 p2 p φ ψ (walk pr (x :: a) (y :: b) (idw p q)) = K.mul (φ (x :: a)) (ψ (y :: b)) := by
  show K.mul (φ (((walk pr (x :: a) (y :: b) (idw p q)).take (p + 1)).map p1))
      (ψ (((walk pr (x :: a) (y :: b) (idw p q)).drop p).map p2)) = _
  rw [walk_front_id pr p1 hp1 p x a y b q ha, walk_back_id pr p2 hp2 p x a y b q ha hb]

include hp1 in
/-- along any other shuffle the front face projects to a degenerate simplex. -/
theorem front_deg : ∀ {p q : Nat} {w : List Bool}, Shuf p q w → ∀ (x : Nat) (a : List Nat) (y : Nat) (b : List Nat),
    a.length = p → b.length = q → w ≠ idw p q → Deg (((walk pr (x :: a) (y :: b) w).take (p + 1)).map p1)
  | _, _, _, Shuf.nil, _, _, _, _, _, _, hne => absurd rfl hne
  | _, _, _, Shuf.t (p := p) (q := q) (w := w) hs, x, a, y, b, ha, hb, hne => by
    cases a with
    | nil => exact nomatch ha
    | cons x' a' =>
      show Deg (p1 (pr x y) :: ((walk pr (x' :: a') (y :: b) w).take (p + 1)).map p1)
      exact Deg.cons _ (front_deg hs x' a' y b (Nat.succ.inj ha) hb (fun e => hne (congrArg (List.cons true) e)))
  | _, _, _, Shuf.f (p := p) (q := q) (w := w) hs, x, a, y, b, ha, hb, hne => by
    cases b with
    | nil => exact nomatch hb
    | cons y' b' =>
      cases p with
      | zero => exact absurd (congrArg (List.cons false) (shuf0 hs)) hne
      | succ p' =>
        obtain ⟨t, ht⟩ := walk_head pr x a y' b' w
        show Deg (((pr x y :: walk pr (x :: a) (y' :: b') w).take (p' + 1 + 1)).map p1)
        rw [ht]
        show Deg (p1 (pr x y) :: p1 (pr x y') :: (t.take p').map p1)
        rw [hp1, hp1]
        exact Deg.here x _

include hp1 in
theorem aw_other {p q : Nat} {w : List Bool} (hs : Shuf p q w) (φ ψ : List Nat → R) (hφ : Normal K φ)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = p) (hb : b.length = q) (hne : w ≠ idw p q) :
    cross K p1 p2 p φ ψ (walk pr (x :: a) (y :: b) w) = K.zero := by
  show K.mul (φ (((walk pr (x :: a) (y :: b) w).take (p + 1)).map p1)) _ = K.zero
  rw [hφ _ (front_deg pr p1 hp1 hs x a y b ha hb hne)]
  lib_ring

include hp1 hp2 in
/-- **Alexander–Whitney after Eilenberg–Zilber**: for normalized φ and any coefficients c on shuffles,
    Σ_(w shuffle) c(w) (φ × ψ)(walk w) = c(idw) φ(a) ψ(b). -/
theorem aw_ez (p q : Nat) (c : List Bool → R) (φ ψ : List Nat → R) (hφ : Normal K φ)
    (x : Nat) (a : List Nat) (y : Nat) (b : List Nat) (ha : a.length = p) (hb : b.length = q) :
    sum (toSemi K) (fun w => K.mul (c w) (cross K p1 p2 p φ ψ (walk pr (x :: a) (y :: b) w))) (sh (p + q) p)
      = K.mul (c (idw p q)) (K.mul (φ (x :: a)) (ψ (y :: b))) := by
  rw [sum_sh_one K p q _ (fun w hs hne => by
    show K.mul (c w) (cross K p1 p2 p φ ψ (walk pr (x :: a) (y :: b) w)) = K.zero
    rw [aw_other pr p1 p2 hp1 K hs φ ψ hφ x a y b ha hb hne]; lib_ring)]
  show K.mul (c (idw p q)) (cross K p1 p2 p φ ψ (walk pr (x :: a) (y :: b) (idw p q))) = _
  rw [aw_id pr p1 p2 hp1 hp2 K p q φ ψ x a y b ha hb]

end LibAWEZ

#print axioms LibAWEZ.walk_front_id
#print axioms LibAWEZ.walk_back_id
#print axioms LibAWEZ.aw_id
#print axioms LibAWEZ.front_deg
#print axioms LibAWEZ.aw_other
#print axioms LibAWEZ.aw_ez
