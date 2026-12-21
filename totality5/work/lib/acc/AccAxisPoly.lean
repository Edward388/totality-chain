/-
  lib/acc/AccAxisPoly.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3c, step c2b):
  a function on points of a finite field (given as FFData) that is a polynomial with at most d+1 coefficients on
  every axis-parallel line (AxLow, by recursion on the first coordinate) equals a polynomial in several variables
  with degree at most d in every variable (axis_poly). Proof: fix d+1 distinct nodes; Lagrange basis polynomials
  lagB (interpolating the Kronecker delta) have value delta at the nodes (lagB_node); by induction every slice at a
  node is a polynomial P_j; the sum of lifts of (lagB a_j, P_j) has the right value since on each first-axis line the
  function and the combination sum_j lagB_j(a) f(a_j, rest) agree at the nodes and have at most d+1 coefficients
  (interpF_unique).
    AxLow, dl, lagB, mem_map_pair, mem_map_inv, nodes_map, len_mapP, evM_one, lagB_node, sumR_delta, sumR_congr,
    pick_slices, line_comb, axis_poly, len_lagB, dl_ne, dl_self, mem_map_fst, allD_of,
    sumR_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMPLin

namespace LibAccAxisPoly
open DetChain LibRing LibPoly LibKumTower LibInterp LibAccMultiLine LibAccMPLin LibAccFFInterp

variable {R : Type} (F : FFData R)

/-- Low degree on every axis-parallel line (recursively on the first coordinate). -/
def AxLow (d : Nat) : (k : Nat) → (List R → R) → Prop
  | 0, _ => True
  | k + 1, f => (∀ xr : List R, ∃ p : List R, p.length ≤ d + 1 ∧ ∀ a, f (a :: xr) = ev F.K p a) ∧
      ∀ a, AxLow d k (fun xr => f (a :: xr))

/-- Kronecker delta. -/
def dl (a b : R) : R := match F.dec a b with
  | isTrue _ => F.K.one
  | isFalse _ => F.K.zero

/-- Lagrange basis polynomial of node b on the nodes nd. -/
def lagB (nd : List R) (b : R) : List R := interpF F (nd.map (fun a => (a, dl F a b)))

theorem mem_map_pair {Y : Type} (g : R → Y) (a : R) : ∀ nd : List R, a ∈ nd → (a, g a) ∈ nd.map (fun x => (x, g x))
  | [], h => nomatch h
  | b :: nd, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_map_pair g a nd h2)

theorem mem_map_inv {Y : Type} (g : R → Y) (x : R) (y : Y) : ∀ nd : List R, (x, y) ∈ nd.map (fun a => (a, g a)) →
    x ∈ nd ∧ y = g x
  | [], h => nomatch h
  | b :: nd, h => by
    cases h with
    | head => exact ⟨List.Mem.head _, rfl⟩
    | tail _ h2 => have r := mem_map_inv g x y nd h2; exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem nodes_map (g : R → R) : ∀ nd : List R, nodes (nd.map (fun a => (a, g a))) = nd
  | [] => rfl
  | a :: nd => congrArg (a :: ·) (nodes_map g nd)

theorem len_mapP {X Y : Type} (h : X → Y) : ∀ l : List X, (l.map h).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mapP h l)

theorem evM_one (u : List R) (a : R) : evM F.K 1 u [a] = ev F.K u a := by
  show evH F.K (fun c => c) a u = ev F.K u a
  induction u with
  | nil => rfl
  | cons c u ih =>
    show F.K.add c (F.K.mul a (evH F.K (fun c => c) a u)) = F.K.add c (F.K.mul a (ev F.K u a))
    rw [ih]

theorem lagB_node (nd : List R) (hd : Dist nd) (a b : R) (ha : a ∈ nd) : ev F.K (lagB F nd b) a = dl F a b :=
  interpF_ok F _ (by rw [nodes_map]; exact hd) a (dl F a b) (mem_map_pair (fun x => dl F x b) a nd ha)

theorem len_lagB (d : Nat) (nd : List R) (hn : nd.length = d + 1) (b : R) : (lagB F nd b).length ≤ d + 1 := by
  have h := len_interpF F (nd.map (fun a => (a, dl F a b)))
  rw [len_mapP, hn] at h
  exact h

theorem dl_ne (a b : R) (h : b ≠ a) : dl F a b = F.K.zero := by
  unfold dl
  cases F.dec a b with
  | isTrue e => exact absurd e.symm h
  | isFalse _ => rfl

theorem dl_self (a : R) : dl F a a = F.K.one := by
  unfold dl
  cases F.dec a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem mem_map_fst {X : Type} (q : R × X) : ∀ l : List (R × X), q ∈ l → q.1 ∈ l.map Prod.fst
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h2 => exact List.Mem.tail _ (mem_map_fst q l h2)

theorem allD_of {X : Type} (Q : X → Prop) : ∀ l : List X, (∀ x, x ∈ l → Q x) → allD Q l
  | [], _ => trivial
  | x :: l, h => ⟨h x (List.Mem.head _), allD_of Q l (fun y hy => h y (List.Mem.tail _ hy))⟩

theorem sumR_zero {X : Type} (nd : List R) (hd : Dist nd) (ai : R) (hai : ai ∈ nd) (c : R → R) :
    ∀ l : List (R × X), (∀ q, q ∈ l → q.1 ≠ ai) →
    sumR F.K 0 ai [] (l.map (fun q => (lagB F nd q.1, c q.1))) = F.K.zero
  | [], _ => rfl
  | q :: l, h => by
    show F.K.add (F.K.mul (ev F.K (lagB F nd q.1) ai) (c q.1)) (sumR F.K 0 ai [] (l.map (fun q => (lagB F nd q.1, c q.1)))) = _
    rw [lagB_node F nd hd ai q.1 hai, dl_ne F ai q.1 (h q (List.Mem.head _)),
      sumR_zero nd hd ai hai c l (fun q' hq => h q' (List.Mem.tail _ hq))]
    generalize c q.1 = v
    lib_ring

/-- Sum with the delta weights picks the entry of the node. -/
theorem sumR_delta {X : Type} (nd : List R) (hd : Dist nd) (ai : R) (hai : ai ∈ nd) (c : R → R) :
    ∀ l : List (R × X), Dist (l.map Prod.fst) → ai ∈ l.map Prod.fst →
    sumR F.K 0 ai [] (l.map (fun q => (lagB F nd q.1, c q.1))) = c ai
  | [], _, h => nomatch h
  | q :: l, ⟨h1, h2⟩, h => by
    show F.K.add (F.K.mul (ev F.K (lagB F nd q.1) ai) (c q.1)) (sumR F.K 0 ai [] (l.map (fun q => (lagB F nd q.1, c q.1)))) = _
    rw [lagB_node F nd hd ai q.1 hai]
    cases h with
    | head =>
      rw [dl_self, sumR_zero F nd hd q.1 hai c l (fun q' hq => h1 q'.1 (mem_map_fst q' l hq))]
      generalize c q.1 = v
      lib_ring
    | tail _ h3 =>
      rw [dl_ne F ai q.1 (fun e => h1 ai h3 e.symm), sumR_delta nd hd ai hai c l h2 h3]
      generalize c ai = v
      lib_ring

theorem sumR_congr (k : Nat) (a : R) (xr : List R) (Lf : R → List R) (c : R → R) :
    ∀ ps : List (R × MP R k), (∀ q, q ∈ ps → evM F.K k q.2 xr = c q.1) →
    sumR F.K k a xr (ps.map (fun q => (Lf q.1, q.2))) =
      sumR F.K 0 a [] (ps.map (fun q => ((Lf q.1, c q.1) : List R × MP R 0)))
  | [], _ => rfl
  | q :: ps, h => by
    show F.K.add (F.K.mul (ev F.K (Lf q.1) a) (evM F.K k q.2 xr)) (sumR F.K k a xr (ps.map (fun q => (Lf q.1, q.2)))) =
      F.K.add (F.K.mul (ev F.K (Lf q.1) a) (c q.1)) (sumR F.K 0 a [] (ps.map (fun q => ((Lf q.1, c q.1) : List R × MP R 0))))
    rw [h q (List.Mem.head _), sumR_congr k a xr Lf c ps (fun q' hq => h q' (List.Mem.tail _ hq))]

theorem pick_slices {X : Type} (P : R → X → Prop) : ∀ nd : List R, (∀ a, a ∈ nd → ∃ M, P a M) →
    ∃ ps : List (R × X), ps.map Prod.fst = nd ∧ ∀ q, q ∈ ps → P q.1 q.2
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | a :: nd, h =>
    match h a (List.Mem.head _), pick_slices P nd (fun b hb => h b (List.Mem.tail _ hb)) with
    | ⟨M, hM⟩, ⟨ps, e, hp⟩ => ⟨(a, M) :: ps, congrArg (a :: ·) e, fun q hq => by
        cases hq with
        | head => exact hM
        | tail _ h2 => exact hp q h2⟩

/-- **On a line: the Lagrange combination of the node values is the function.** -/
theorem line_comb {X : Type} (d : Nat) (nd : List R) (hd : Dist nd) (hn : nd.length = d + 1) (g : R → R)
    (p : List R) (hp : p.length ≤ d + 1) (hg : ∀ a, g a = ev F.K p a) (ps : List (R × X)) (e : ps.map Prod.fst = nd)
    (a : R) : sumR F.K 0 a [] (ps.map (fun q => ((lagB F nd q.1, g q.1) : List R × MP R 0))) = g a := by
  have hin : ∀ q, q ∈ ps → q.1 ∈ nd := fun q hq => by rw [← e]; exact mem_map_fst q ps hq
  let lps : List (List R × MP R 0) := ps.map (fun q => ((lagB F nd q.1, g q.1) : List R × MP R 0))
  let u : List R := sumLift F.K 0 lps
  have hu : ∀ b, sumR F.K 0 b [] lps = ev F.K u b := fun b => by
    rw [← evM_one, ← evM_sumLift]
  have hdeg : DegLe d 1 u := deg_sumLift F.K d 0 lps
    (allD_map (fun q => q ∈ ps) _ _ (fun q _ => ⟨len_lagB F d nd hn q.1, trivial⟩) ps (allD_of _ ps (fun q h => h)))
  let ws := nd.map (fun x => (x, g x))
  have hws : Dist (nodes ws) := by rw [nodes_map]; exact hd
  have hlw : ws.length = d + 1 := by rw [len_mapP]; exact hn
  have hdn : Dist (ps.map Prod.fst) := by rw [e]; exact hd
  have h1 := interpF_unique F ws hws u (by rw [hlw]; exact hdeg.1) (fun x y hxy => by
    have r := mem_map_inv g x y nd hxy
    rw [r.2, ← hu]
    exact sumR_delta F nd hd x r.1 g ps hdn (by rw [e]; exact r.1)) a
  have h2 := interpF_unique F ws hws p (by rw [hlw]; exact hp) (fun x y hxy => by
    have r := mem_map_inv g x y nd hxy
    rw [r.2]; exact (hg x).symm) a
  rw [hu, h1, ← h2, hg]

/-- **Low degree on axis-parallel lines gives a polynomial in several variables.** -/
theorem axis_poly (d : Nat) (nd : List R) (hd : Dist nd) (hn : nd.length = d + 1) :
    ∀ (k : Nat) (f : List R → R), AxLow F d k f →
      ∃ P : MP R k, DegLe d k P ∧ ∀ x : List R, x.length = k → f x = evM F.K k P x
  | 0, f, _ => ⟨(f [] : R), trivial, fun x hx => by
      match x, hx with
      | [], _ => rfl⟩
  | k + 1, f, hf =>
    match pick_slices (fun a (M : MP R k) => DegLe d k M ∧ ∀ xr : List R, xr.length = k → f (a :: xr) = evM F.K k M xr)
      nd (fun a _ => axis_poly d nd hd hn k (fun xr => f (a :: xr)) (hf.2 a)) with
    | ⟨ps, e, hps⟩ =>
      ⟨sumLift F.K k (ps.map (fun q => (lagB F nd q.1, q.2))),
       deg_sumLift F.K d k _ (allD_map (fun q => q ∈ ps) _ _
         (fun q hq => ⟨len_lagB F d nd hn q.1, (hps q hq).1⟩) ps (allD_of _ ps (fun q h => h))),
       fun x hx => by
        match x, hx with
        | a :: xr, hx =>
          have hl : xr.length = k := Nat.succ.inj hx
          rw [evM_sumLift, sumR_congr F k a xr (lagB F nd) (fun b => f (b :: xr)) ps
            (fun q hq => ((hps q hq).2 xr hl).symm)]
          match hf.1 xr with
          | ⟨p, hp, hg⟩ => exact (line_comb F d nd hd hn (fun b => f (b :: xr)) p hp hg ps e a).symm⟩

end LibAccAxisPoly

#print axioms LibAccAxisPoly.mem_map_pair
#print axioms LibAccAxisPoly.mem_map_inv
#print axioms LibAccAxisPoly.nodes_map
#print axioms LibAccAxisPoly.len_mapP
#print axioms LibAccAxisPoly.evM_one
#print axioms LibAccAxisPoly.lagB_node
#print axioms LibAccAxisPoly.len_lagB
#print axioms LibAccAxisPoly.dl_ne
#print axioms LibAccAxisPoly.dl_self
#print axioms LibAccAxisPoly.mem_map_fst
#print axioms LibAccAxisPoly.allD_of
#print axioms LibAccAxisPoly.sumR_zero
#print axioms LibAccAxisPoly.sumR_delta
#print axioms LibAccAxisPoly.sumR_congr
#print axioms LibAccAxisPoly.pick_slices
#print axioms LibAccAxisPoly.line_comb
#print axioms LibAccAxisPoly.axis_poly
