/-
  T333 piece Mot106. found/Mot106 -- Hilbert's Nullstellensatz (hilbert_null): over an
  algebraically closed field F (closedness a hypothesis), if g in F[x_1, ..., x_k] vanishes at every
  common zero of P_1, ..., P_s, then some power g^N lies in the ideal (P_1, ..., P_s).

  Rabinowitsch: in one more variable t, the polynomials 1 - t g, P_1, ..., P_s have no common zero,
  so Mot105 gives 1 = (1 - t g) c_0(t) + sum_i P_i c_i(t). Instead of substituting t = 1/g, apply
  the additive functional L_N(c) = sum_j g^(N-j) c_j (Lg) to the t-coefficients: L_N(1) = g^N
  (L_one), L_N((1 - t g) d) = d_N = 0 for N = |d| (L_lin), and L_N maps families of ideal members
  to ideal members (L_in, coef_in).
    * Lg; add4, L_congr, L_add, L_in, L_one, L_lin, coef_m1, coef_m2, cf_add, cf_mul, dot_split,
      coef_in, ev_u, hilbert_null.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot105

namespace Found.Mot106

open DetChain (CRing add_zero' mul_zero neg_mul_left)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU pw)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal mul_congr_l)
open Found.Mot60 (ZTest PolT mk ext_mk polRing)
open Found.Mot62 (cH)
open Found.Mot86 (dotI InI dot_nil_r in_zero in_add in_mul)
open Found.Mot88 (tow evT)
open Found.Mot94 (hd0 tl0)
open Found.Mot97 (ev_gen)
open Found.Mot100 (evT_cH)
open Found.Mot104 (NoZ)
open Found.Mot105 (in_mem weak_null)

section
variable {R : Type} (K : CRing R)

/-- L_N(c) = sum_j g^(N-j) c_j. -/
def Lg (g : R) : Nat -> (Nat -> R) -> R
  | 0, c => c 0
  | N + 1, c => K.add (K.mul g (Lg g N c)) (c (N + 1))

theorem add4 (x y z w : R) : K.add (K.add x y) (K.add z w) = K.add (K.add x z) (K.add y w) := by
  rw [K.add_assoc, <- K.add_assoc y, K.add_comm y z, K.add_assoc z, <- K.add_assoc]

theorem L_congr (g : R) (c a : Nat -> R) (h : forall j, c j = a j) : forall N, Lg K g N c = Lg K g N a
  | 0 => h 0
  | N + 1 => by
    show K.add (K.mul g (Lg K g N c)) (c (N + 1)) = K.add (K.mul g (Lg K g N a)) (a (N + 1))
    rw [L_congr g c a h N, h]

theorem L_add (g : R) (c a b : Nat -> R) (h : forall j, c j = K.add (a j) (b j)) :
    forall N, Lg K g N c = K.add (Lg K g N a) (Lg K g N b)
  | 0 => h 0
  | N + 1 => by
    show K.add (K.mul g (Lg K g N c)) (c (N + 1)) =
      K.add (K.add (K.mul g (Lg K g N a)) (a (N + 1))) (K.add (K.mul g (Lg K g N b)) (b (N + 1)))
    rw [L_add g c a b h N, h, K.distrib, add4]

theorem L_in (gens : List R) (g : R) (c : Nat -> R) (h : forall j, InI K gens (c j)) : forall N, InI K gens (Lg K g N c)
  | 0 => h 0
  | N + 1 => in_add K gens _ _ (in_mul K gens g _ (L_in gens g c h N)) (h (N + 1))

theorem L_one (g : R) (c : Nat -> R) (h0 : c 0 = K.one) (h1 : forall j, c (j + 1) = K.zero) :
    forall N, Lg K g N c = pw K g N
  | 0 => h0
  | N + 1 => by
    show K.add (K.mul g (Lg K g N c)) (c (N + 1)) = K.mul g (pw K g N)
    rw [L_one g c h0 h1 N, h1, add_zero']

theorem L_lin (g : R) (c d : Nat -> R) (h0 : c 0 = d 0) (h1 : forall j, c (j + 1) = K.add (d (j + 1)) (K.mul (K.neg g) (d j))) :
    forall N, Lg K g N c = d N
  | 0 => h0
  | N + 1 => by
    show K.add (K.mul g (Lg K g N c)) (c (N + 1)) = d (N + 1)
    rw [L_lin g c d h0 h1 N, h1, neg_mul_left, K.add_comm (d (N + 1)), <- K.add_assoc, K.add_neg, K.zero_add]

theorem coef_m1 (a : R) (q : List R) (j : Nat) : coef K (mulR K [a] q) j = K.mul a (coef K q j) := by
  show coef K (addR K (scal K a q) [K.zero]) j = _
  rw [coef_add, coef_scal]
  have z : coef K [K.zero] j = K.zero := by cases j <;> rfl
  rw [z, add_zero']

theorem coef_m2 (a b : R) (q : List R) :
    coef K (mulR K [a, b] q) 0 = K.mul a (coef K q 0) /\
      forall j, coef K (mulR K [a, b] q) (j + 1) = K.add (K.mul a (coef K q (j + 1))) (K.mul b (coef K q j)) := by
  refine ⟨?_, fun j => ?_⟩
  · show coef K (addR K (scal K a q) (K.zero :: mulR K [b] q)) 0 = _
    rw [coef_add, coef_scal]
    exact add_zero' K _
  · show coef K (addR K (scal K a q) (K.zero :: mulR K [b] q)) (j + 1) = _
    rw [coef_add, coef_scal]
    exact congrArg (K.add _) (coef_m1 K b q j)

theorem dot_split {S : Type} (L : CRing S) (u : S) (gs : List S) : forall cs : List S,
    dotI L (u :: gs) cs = L.add (L.mul u (hd0 L cs)) (dotI L gs (tl0 cs))
  | [] => by
    show L.zero = L.add (L.mul u L.zero) (dotI L gs [])
    rw [mul_zero, dot_nil_r, add_zero']
  | _ :: _ => rfl

end

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem cf_add (p q : PolT K Z) (j : Nat) :
    coef K ((polRing K Z).add p q).1 j = K.add (coef K p.1 j) (coef K q.1 j) :=
  (ext_mk K Z _ j).trans (coef_add K _ _ j)

theorem cf_mul (p q : PolT K Z) (j : Nat) : coef K ((polRing K Z).mul p q).1 j = coef K (mulR K p.1 q.1) j :=
  ext_mk K Z _ j

/-- Every coefficient of a combination of the lifted generators lies in their ideal. -/
theorem coef_in (Ps : List R) : forall (gs : List R) (cs : List (PolT K Z)), (forall P, P ∈ gs -> InI K Ps P) ->
    forall j, InI K Ps (coef K (dotI (polRing K Z) (gs.map (cH K Z).f) cs).1 j)
  | [], _, _, j => by
    show InI K Ps (coef K [] j)
    exact in_zero K Ps
  | _ :: _, [], _, j => by
    show InI K Ps (coef K [] j)
    exact in_zero K Ps
  | P :: gs, c :: cs, h, j => by
    rw [show dotI (polRing K Z) ((P :: gs).map (cH K Z).f) (c :: cs) =
      (polRing K Z).add ((polRing K Z).mul ((cH K Z).f P) c) (dotI (polRing K Z) (gs.map (cH K Z).f) cs) from rfl,
      cf_add, cf_mul]
    have m : coef K (mulR K ((cH K Z).f P).1 c.1) j = K.mul (coef K c.1 j) P :=
      ((mul_congr_l K c.1 _ [P] (ext_mk K Z [P])) j).trans ((coef_m1 K P c.1 j).trans (K.mul_comm _ _))
    refine (congrArg (fun x => InI K Ps (K.add x _)) m).mpr ?_
    exact in_add K Ps _ _ (in_mul K Ps _ P (h P (List.Mem.head _)))
      (coef_in Ps gs cs (fun Q hQ => h Q (List.Mem.tail _ hQ)) j)

end

section
variable {R : Type} (F : Fld R)

theorem ev_u (k : Nat) (pt : List R) (g : (tow F k).T) (hg : (evT F k (tl0 pt)).f g = F.zero) :
    (evT F (k + 1) pt).f (mk (tow F k).K (tow F k).Z [(tow F k).K.one, (tow F k).K.neg g]) = F.one := by
  refine (ev_gen F k pt _).trans ?_
  refine (Found.Mot69.ev_ext F.toCRing _ _ ([(tow F k).K.one, (tow F k).K.neg g].map (evT F k (tl0 pt)).f)
    (Found.Mot63.map_congr (tow F k).K F.toCRing (evT F k (tl0 pt)) _ _
      (ext_mk (tow F k).K (tow F k).Z _))).trans ?_
  show F.add ((evT F k (tl0 pt)).f (tow F k).K.one)
    (F.mul (hd0 F.toCRing pt) (F.add ((evT F k (tl0 pt)).f ((tow F k).K.neg g)) (F.mul (hd0 F.toCRing pt) F.zero))) = F.one
  rw [(evT F k (tl0 pt)).one, (evT F k (tl0 pt)).neg, hg, DetN.neg_zero' F.toCRing, mul_zero, add_zero', mul_zero,
    add_zero']

/-- Hilbert's Nullstellensatz. -/
theorem hilbert_null (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (Ps : List (tow F k).T) (g : (tow F k).T)
    (hz : forall pt : List R, (forall p, p ∈ Ps -> (evT F k pt).f p = F.zero) -> (evT F k pt).f g = F.zero) :
    Exists fun N => InI (tow F k).K Ps (pw (tow F k).K g N) := by
  let K := (tow F k).K
  let Z := (tow F k).Z
  let u : PolT K Z := mk K Z [K.one, K.neg g]
  let gens : List (tow F (k + 1)).T := u :: Ps.map (cH K Z).f
  have noz : NoZ F (k + 1) gens := fun pt hpt => by
    have hP : forall p, p ∈ Ps -> (evT F k (tl0 pt)).f p = F.zero := fun p hp =>
      (evT_cH F k pt p).symm.trans (hpt _ (List.Mem.tail _ (Found.Mot104.mem_mapf' _ p Ps hp)))
    exact F.one_ne_zero ((ev_u F k pt g (hz _ hP)).symm.trans (hpt u (List.Mem.head _)))
  have ⟨cs, e⟩ := weak_null F closed (k + 1) gens noz
  let c0 : PolT K Z := hd0 (polRing K Z) cs
  let rest : PolT K Z := dotI (polRing K Z) (Ps.map (cH K Z).f) (tl0 cs)
  have e2 : (polRing K Z).one = (polRing K Z).add ((polRing K Z).mul u c0) rest :=
    e.trans (dot_split (polRing K Z) u _ cs)
  have hc : forall j, coef K (polRing K Z).one.1 j =
      K.add (coef K (mulR K [K.one, K.neg g] c0.1) j) (coef K rest.1 j) := fun j => by
    rw [e2, cf_add, cf_mul, mul_congr_l K c0.1 _ _ (ext_mk K Z _) j]
  let N := c0.1.length
  have t := L_add K g _ _ _ hc N
  have t1 : Lg K g N (coef K (polRing K Z).one.1) = pw K g N :=
    L_one K g _ (ext_mk K Z [K.one] 0) (fun j => ext_mk K Z [K.one] (j + 1)) N
  have t2 : Lg K g N (coef K (mulR K [K.one, K.neg g] c0.1)) = K.zero := by
    have m := coef_m2 K K.one (K.neg g) c0.1
    refine (L_lin K g _ (coef K c0.1) (m.1.trans (K.one_mul _)) (fun j => (m.2 j).trans ?_) N).trans
      (Found.Mot69.coef_len' K c0.1 N (Nat.le_refl _))
    rw [K.one_mul]
  rw [t1, t2, K.zero_add] at t
  refine ⟨N, ?_⟩
  rw [t]
  exact L_in K Ps g _ (coef_in K Z Ps Ps (tl0 cs) (fun P hP => in_mem K P Ps hP)) N

end

end Found.Mot106

#print axioms Found.Mot106.add4
#print axioms Found.Mot106.L_congr
#print axioms Found.Mot106.L_add
#print axioms Found.Mot106.L_in
#print axioms Found.Mot106.L_one
#print axioms Found.Mot106.L_lin
#print axioms Found.Mot106.coef_m1
#print axioms Found.Mot106.coef_m2
#print axioms Found.Mot106.dot_split
#print axioms Found.Mot106.cf_add
#print axioms Found.Mot106.cf_mul
#print axioms Found.Mot106.coef_in
#print axioms Found.Mot106.ev_u
#print axioms Found.Mot106.hilbert_null
