/-
  T333 piece Mot65. found/Mot65 -- over a field, a vanishing determinant has a nonzero kernel
  vector: det(c_1, ..., c_n) = 0 gives x /= 0 with sum x_j c_j = 0 on rows < n.

  If every column has row-0 entry 0, the n columns read from row 1 on are n columns with n - 1
  rows, dependent by Mot64 dep. Otherwise a pivot column p with p(0) /= 0 is moved to the front
  (move: det(A, B, p, Q) = (-1)^|B| det(A, p, B, Q), by adjacent swaps), every other column c is
  replaced by el p c = c - c(0) p(0)^{-1} p without changing the determinant (one_rep, all_rep:
  linearity and two equal columns), and the Laplace expansion along row 0 then has one term,
  det(p, el c ...) = p(0) det(el c ... read from row 1) (lapS_zero, det_piv). So the smaller
  determinant vanishes, induction gives a dependency of the cleared columns, and it is rebuilt into
  a dependency of the original columns as in Mot64 (rebuild). Hence sing.
    * sgn_neg, neg_eq_zero, sgn_eq_zero, mul_eq_zero, move, el_clin, one_rep, all_rep, lapS_zero,
      det_piv, map_el_zero, rebuild, sing.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot64

namespace Found.Mot65

open DetChain (add_zero' mul_zero zero_mul' neg_mul_left neg_neg')
open Found.Mot1 (Fld)
open Found.Mot64 (lc nz el piv lc_zero_row lc_shc lc_app el_zero lc_el lc_el0 nz_ins split_at dep)

section
variable {R : Type} (F : Fld R)

theorem sgn_neg : forall (k : Nat) (x : R), DetN.sgn F.toCRing k (F.neg x) = F.neg (DetN.sgn F.toCRing k x)
  | 0, _ => rfl
  | k + 1, x => by
    show F.neg (DetN.sgn F.toCRing k (F.neg x)) = F.neg (F.neg (DetN.sgn F.toCRing k x))
    rw [sgn_neg k x]

theorem neg_eq_zero (y : R) (h : F.neg y = F.zero) : y = F.zero := by
  rw [<- neg_neg' F.toCRing y, h, DetN.neg_zero']

theorem sgn_eq_zero : forall (k : Nat) (x : R), DetN.sgn F.toCRing k x = F.zero -> x = F.zero
  | 0, _, h => h
  | k + 1, x, h => sgn_eq_zero k x (neg_eq_zero F _ h)

theorem mul_eq_zero (a b : R) (ha : a = F.zero -> False) (h : F.mul a b = F.zero) : b = F.zero := by
  rw [<- F.one_mul b, <- F.mul_inv a ha, F.mul_comm a, F.mul_assoc, h, mul_zero]

/-- Move column p to the front of B. -/
theorem move (N : Nat) (p : Nat -> R) (Q : List (Nat -> R)) : forall (B A : List (Nat -> R)),
    (A ++ (B ++ p :: Q)).length = N ->
    DetN.det F.toCRing N (A ++ (B ++ p :: Q)) = DetN.sgn F.toCRing B.length (DetN.det F.toCRing N (A ++ p :: (B ++ Q)))
  | [], _, _ => rfl
  | b :: B, A, hl => by
    have e1 : A ++ ((b :: B) ++ p :: Q) = (A ++ [b]) ++ (B ++ p :: Q) := (DetN.app_assoc' A [b] _).symm
    have hl1 : ((A ++ [b]) ++ (B ++ p :: Q)).length = N := by rw [<- e1]; exact hl
    have e2 : (A ++ [b]) ++ p :: (B ++ Q) = A ++ b :: p :: (B ++ Q) := DetN.app_assoc' A [b] _
    have hl2 : (A ++ b :: p :: (B ++ Q)).length = N := by
      rw [<- hl, DetN.len_app', DetN.len_app']
      have q1 := DetN.len_app' B Q
      have q2 := DetN.len_app' B (p :: Q)
      exact congrArg (fun k => A.length + k) ((congrArg (fun k => k + 2) q1).trans (congrArg (fun k => k + 1) q2).symm)
    rw [e1, move N p Q B (A ++ [b]) hl1, e2, DetN.det_swap F.toCRing N A (B ++ Q) b p hl2, sgn_neg]
    rfl

theorem el_clin (p c : Nat -> R) (r : Nat) :
    el F p c r = DetN.clin F.toCRing F.one c (F.neg (F.mul (c 0) (F.inv (p 0)))) p r := by
  show F.add (c r) (F.neg (F.mul (F.mul (c 0) (F.inv (p 0))) (p r))) =
    F.add (F.mul F.one (c r)) (F.mul (F.neg (F.mul (c 0) (F.inv (p 0)))) (p r))
  rw [F.one_mul, neg_mul_left]

theorem one_rep (n : Nat) (p c : Nat -> R) (Pre S : List (Nat -> R)) (hl : (p :: (Pre ++ c :: S)).length = n) :
    DetN.det F.toCRing n (p :: (Pre ++ el F p c :: S)) = DetN.det F.toCRing n (p :: (Pre ++ c :: S)) := by
  have e1 : DetN.det F.toCRing n (p :: (Pre ++ el F p c :: S)) =
      DetN.det F.toCRing n ((p :: Pre) ++ DetN.clin F.toCRing F.one c (F.neg (F.mul (c 0) (F.inv (p 0)))) p :: S) :=
    DetN.det_congr F.toCRing n _ _ ⟨fun _ _ => rfl, DetN.peq_app n Pre Pre _ _ (DetN.peq_refl n Pre)
      ⟨fun r _ => el_clin F p c r, DetN.peq_refl n S⟩⟩
  have e2 := DetN.det_lin F.toCRing n (p :: Pre) S c p F.one (F.neg (F.mul (c 0) (F.inv (p 0)))) hl
  have hl' : (p :: (Pre ++ p :: S)).length = n := (congrArg Nat.succ (DetN.len_col Pre S p c)).trans hl
  have e3 : DetN.det F.toCRing n ((p :: Pre) ++ p :: S) = F.zero := DetN.det_eq_cols F.toCRing n S p Pre [] hl'
  rw [e1, e2, e3, mul_zero, add_zero', F.one_mul]
  rfl

theorem all_rep (n : Nat) (p : Nat -> R) : forall (S Pre : List (Nat -> R)), (p :: (Pre ++ S)).length = n ->
    DetN.det F.toCRing n (p :: (Pre ++ S.map (el F p))) = DetN.det F.toCRing n (p :: (Pre ++ S))
  | [], _, _ => rfl
  | c :: S, Pre, hl => by
    have a1 : Pre ++ el F p c :: S.map (el F p) = (Pre ++ [el F p c]) ++ S.map (el F p) := (DetN.app_assoc' Pre [el F p c] _).symm
    have a2 : (Pre ++ [el F p c]) ++ S = Pre ++ el F p c :: S := DetN.app_assoc' Pre [el F p c] S
    have hl1 : (p :: ((Pre ++ [el F p c]) ++ S)).length = n := by
      rw [a2]
      exact (congrArg Nat.succ (DetN.len_col Pre S (el F p c) c)).trans hl
    show DetN.det F.toCRing n (p :: (Pre ++ el F p c :: S.map (el F p))) = DetN.det F.toCRing n (p :: (Pre ++ c :: S))
    rw [a1, all_rep n p S (Pre ++ [el F p c]) hl1, a2]
    exact one_rep F n p c Pre S hl

theorem lapS_zero (D : List (Nat -> R) -> R) (suf : List (Nat -> R)) : forall (M pre : List (Nat -> R)),
    (forall c, c ∈ M -> c 0 = F.zero) -> DetN.lapS F.toCRing D pre M suf = F.zero
  | [], _, _ => rfl
  | c :: M, pre, h => by
    show F.add (DetN.sgn F.toCRing pre.length (F.mul (c 0) (D ((pre ++ (M ++ suf)).map DetN.shc))))
      (DetN.lapS F.toCRing D (pre ++ [c]) M suf) = F.zero
    rw [h c (List.Mem.head _), zero_mul', DetN.sgn_zero, F.zero_add,
      lapS_zero D suf M (pre ++ [c]) (fun d hd => h d (List.Mem.tail _ hd))]

/-- Laplace along row 0 with one nonzero entry. -/
theorem det_piv (n : Nat) (p : Nat -> R) (M : List (Nat -> R)) (hM : forall c, c ∈ M -> c 0 = F.zero) :
    DetN.det F.toCRing (n + 1) (p :: M) = F.mul (p 0) (DetN.det F.toCRing n (M.map DetN.shc)) := by
  show F.add (F.mul (p 0) (DetN.det F.toCRing n ((M ++ []).map DetN.shc)))
    (DetN.lapS F.toCRing (DetN.det F.toCRing n) [p] M []) = _
  rw [lapS_zero F _ [] M [p] hM, add_zero', DetN.app_nil']

theorem map_el_zero (p : Nat -> R) (hp : p 0 = F.zero -> False) : forall (L : List (Nat -> R)) (c : Nat -> R),
    c ∈ L.map (el F p) -> c 0 = F.zero
  | [], _, h => nomatch h
  | d :: L, c, h => by
    have h' : c ∈ el F p d :: L.map (el F p) := h
    cases h' with
    | head => exact el_zero F p d hp
    | tail _ h2 => exact map_el_zero p hp L c h2

/-- A dependency of the cleared columns gives one of the original columns. -/
theorem rebuild (n : Nat) (P Q : List (Nat -> R)) (p : Nat -> R) (hp : p 0 = F.zero -> False) (ys : List R)
    (hyl : ys.length = P.length + Q.length) (hynz : nz F ys)
    (hy0 : forall r, r < n -> lc F ys (((P ++ Q).map (el F p)).map DetN.shc) r = F.zero) :
    Exists fun xs : List R => xs.length = (P ++ p :: Q).length /\ nz F xs /\
      forall r, r < n + 1 -> lc F xs (P ++ p :: Q) r = F.zero := by
  have ⟨yP, yQ, eys, ha, hb⟩ := split_at Q P ys hyl
  subst eys
  have key : forall r, lc F (yP ++ F.neg (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0))) :: yQ) (P ++ p :: Q) r =
      lc F (yP ++ yQ) ((P ++ Q).map (el F p)) r := fun r => by
    rw [lc_el F p r (yP ++ yQ) (P ++ Q), lc_app F (_ :: yQ) (p :: Q) r yP P ha, lc_app F yQ Q r yP P ha]
    show F.add (lc F yP P r) (F.add (F.mul (F.neg (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0)))) (p r)) (lc F yQ Q r)) =
      F.add (F.add (lc F yP P r) (lc F yQ Q r)) (F.neg (F.mul (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0))) (p r)))
    rw [neg_mul_left, F.add_comm (F.neg _) (lc F yQ Q r), <- F.add_assoc]
  refine ⟨yP ++ F.neg (F.mul (lc F (yP ++ yQ) (P ++ Q) 0) (F.inv (p 0))) :: yQ, ?_, nz_ins F _ yQ yP hynz, fun r hr => ?_⟩
  · rw [DetN.len_app', DetN.len_app', ha]
    exact congrArg (fun k => P.length + Nat.succ k) hb
  · rw [key r]
    cases r with
    | zero => exact lc_el0 F p hp (yP ++ yQ) (P ++ Q)
    | succ r =>
      rw [<- lc_shc F (yP ++ yQ) ((P ++ Q).map (el F p)) r]
      exact hy0 r (Nat.lt_of_succ_lt_succ hr)

/-- A vanishing determinant has a nonzero kernel vector. -/
theorem sing : forall (n : Nat) (cs : List (Nat -> R)), cs.length = n -> DetN.det F.toCRing n cs = F.zero ->
    Exists fun xs : List R => xs.length = cs.length /\ nz F xs /\ forall r, r < n -> lc F xs cs r = F.zero
  | 0, _, _, hd => absurd hd F.one_ne_zero
  | n + 1, cs, hl, hd => by
    cases piv F cs with
    | inl hz =>
      have hl' : (cs.map DetN.shc).length = n + 1 := (DetN.len_map' _ cs).trans hl
      have ⟨xs, hxl, hxnz, hx0⟩ := dep F n (cs.map DetN.shc) hl'
      refine ⟨xs, hxl.trans (DetN.len_map' _ cs), hxnz, fun r hr => ?_⟩
      cases r with
      | zero => exact lc_zero_row F xs cs hz
      | succ r =>
        rw [<- lc_shc F xs cs r]
        exact hx0 r (Nat.lt_of_succ_lt_succ hr)
    | inr h =>
      have ⟨P, p, Q, e, hp⟩ := h
      subst e
      have hPQ : (P ++ Q).length = n := by
        rw [DetN.len_app'] at hl
        rw [DetN.len_app']
        exact Nat.succ.inj hl
      have h1 := move F (n + 1) p Q P [] hl
      have h2 := all_rep F (n + 1) p (P ++ Q) [] (congrArg Nat.succ hPQ)
      have h3 := det_piv F n p ((P ++ Q).map (el F p)) (map_el_zero F p hp (P ++ Q))
      have d0 : DetN.det F.toCRing (n + 1) (p :: (P ++ Q)) = F.zero := sgn_eq_zero F _ _ (h1.symm.trans hd)
      have d1 : DetN.det F.toCRing n (((P ++ Q).map (el F p)).map DetN.shc) = F.zero :=
        mul_eq_zero F _ _ hp (h3.symm.trans (h2.trans d0))
      have hM : (((P ++ Q).map (el F p)).map DetN.shc).length = n :=
        (DetN.len_map' _ _).trans ((DetN.len_map' _ _).trans hPQ)
      have ⟨ys, hyl, hynz, hy0⟩ := sing n _ hM d1
      have hyl' : ys.length = P.length + Q.length := by
        rw [hyl, DetN.len_map', DetN.len_map', DetN.len_app']
      exact rebuild F n P Q p hp ys hyl' hynz hy0

end

end Found.Mot65

#print axioms Found.Mot65.sgn_neg
#print axioms Found.Mot65.neg_eq_zero
#print axioms Found.Mot65.sgn_eq_zero
#print axioms Found.Mot65.mul_eq_zero
#print axioms Found.Mot65.move
#print axioms Found.Mot65.el_clin
#print axioms Found.Mot65.one_rep
#print axioms Found.Mot65.all_rep
#print axioms Found.Mot65.lapS_zero
#print axioms Found.Mot65.det_piv
#print axioms Found.Mot65.map_el_zero
#print axioms Found.Mot65.rebuild
#print axioms Found.Mot65.sing
