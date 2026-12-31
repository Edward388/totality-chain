/-
  ym/HalfTurn — T45, CL1-b3 (Band0, region of BandP, step 47m-15cm): **a half turn of the three numbers of each link keeps the product of the pivots and the length**.
  The half turn about (a, b, 1) is v ↦ 2 j <(a, b, 1), v> (a, b, 1) − v, where j (1 + a² + b²) = 1.
    ht       the half turn of the numbers p, q, r of a function; ht_p ht_q ht_r ht_n
    ht_inv   **it keeps the pivots** (Inv of ym/RotPiv): it is A C D C⁻¹ A⁻¹, with A and C products of two shears and D the half turn of the pair p, q
    ht_su    **it keeps the sum of the squares**
    al       the same for a list of links with separate numbers; al_p al_q al_r al_n, al_inv, al_su
  The rotation of ym/TorBase is a half turn about an axis whose third number is not 0, so it is of this form at each link.  The numbers of the links of the box are not inserted
  here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RotPiv

namespace HalfTurn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open RotPiv
open PivFun (su)
open ModeSum (su_ext su_add)
open BoxPiv (pick pick_t pick_f)

/-- <(a, b, 1), v> times 2 j -/
def dt (a b j x y z : Q) : Q := ratR.mul (ratR.add j j) (ratR.add (ratR.add (ratR.mul a x) (ratR.mul b y)) z)

/-- **the half turn of three numbers** -/
def ht (p q r : Nat) (a b j : Q) (f : Nat → Q) (i : Nat) : Q :=
  pick (ratR.add (ratR.mul a (dt a b j (f p) (f q) (f r))) (ratR.neg (f p)))
    (pick (ratR.add (ratR.mul b (dt a b j (f p) (f q) (f r))) (ratR.neg (f q)))
      (pick (ratR.add (dt a b j (f p) (f q) (f r)) (ratR.neg (f r))) (f i) (Nat.decEq i r)) (Nat.decEq i q)) (Nat.decEq i p)

section
variable (p q r : Nat) (a b j : Q)

theorem ht_p (f : Nat → Q) : ht p q r a b j f p = ratR.add (ratR.mul a (dt a b j (f p) (f q) (f r))) (ratR.neg (f p)) := pick_t _ _ rfl _
theorem ht_q (h : q ≠ p) (f : Nat → Q) : ht p q r a b j f q = ratR.add (ratR.mul b (dt a b j (f p) (f q) (f r))) (ratR.neg (f q)) := (pick_f _ _ h _).trans (pick_t _ _ rfl _)
theorem ht_r (h : r ≠ p) (k : r ≠ q) (f : Nat → Q) : ht p q r a b j f r = ratR.add (dt a b j (f p) (f q) (f r)) (ratR.neg (f r)) :=
  (pick_f _ _ h _).trans ((pick_f _ _ k _).trans (pick_t _ _ rfl _))
theorem ht_n (f : Nat → Q) (i : Nat) (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) : ht p q r a b j f i = f i := (pick_f _ _ h1 _).trans ((pick_f _ _ h2 _).trans (pick_f _ _ h3 _))

variable (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (hj : ratR.mul j (ratR.add ratR.one (ratR.add (ratR.mul a a) (ratR.mul b b))) = ratR.one)

/-- the eight steps -/
def st (f : Nat → Q) : Nat → Q :=
  shr p r a (shr q r b (shr r p (ratR.neg (ratR.mul a j)) (shr r q (ratR.neg (ratR.mul b j)) (rt p q (ratR.neg ratR.one) ratR.zero (shr r q (ratR.mul b j) (shr r p (ratR.mul a j) (shr q r (ratR.neg b) (shr p r (ratR.neg a) f))))))))

include pq pr qr hj in
theorem st_ht (f : Nat → Q) (i : Nat) : st p q r a b j f i = ht p q r a b j f i := by
  have qp : q ≠ p := fun e => pq e.symm
  have rp : r ≠ p := fun e => pr e.symm
  have rq : r ≠ q := fun e => qr e.symm
  unfold st
  -- the values at p, q, r after each step
  have a1 := shr_p p r (ratR.neg a) f
  have a2 := shr_n p r (ratR.neg a) f q qp
  have a3 := shr_n p r (ratR.neg a) f r rp
  have a4 := fun i (h1 : i ≠ p) (_ : i ≠ q) (_ : i ≠ r) => shr_n p r (ratR.neg a) f i h1
  generalize shr p r (ratR.neg a) f = g1 at a1 a2 a3 a4 ⊢
  have b1 := (shr_n q r (ratR.neg b) g1 p pq).trans a1
  have b2 := shr_p q r (ratR.neg b) g1
  have b3 := (shr_n q r (ratR.neg b) g1 r rq).trans a3
  rw [a2, a3] at b2
  have b4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (shr_n q r (ratR.neg b) g1 i h2).trans (a4 i h1 h2 h3)
  generalize shr q r (ratR.neg b) g1 = g2 at b1 b2 b3 b4 ⊢
  have c1 := (shr_n r p (ratR.mul a j) g2 p pr).trans b1
  have c2 := (shr_n r p (ratR.mul a j) g2 q qr).trans b2
  have c3 := shr_p r p (ratR.mul a j) g2
  rw [b1, b3] at c3
  have c4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (shr_n r p (ratR.mul a j) g2 i h3).trans (b4 i h1 h2 h3)
  generalize shr r p (ratR.mul a j) g2 = g3 at c1 c2 c3 c4 ⊢
  have d1 := (shr_n r q (ratR.mul b j) g3 p pr).trans c1
  have d2 := (shr_n r q (ratR.mul b j) g3 q qr).trans c2
  have d3 := shr_p r q (ratR.mul b j) g3
  rw [c2, c3] at d3
  have d4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (shr_n r q (ratR.mul b j) g3 i h3).trans (c4 i h1 h2 h3)
  generalize shr r q (ratR.mul b j) g3 = g4 at d1 d2 d3 d4 ⊢
  have e1 := rt_p p q (ratR.neg ratR.one) ratR.zero g4
  have e2 := rt_q p q (ratR.neg ratR.one) ratR.zero pq g4
  rw [d1, d2] at e1 e2
  have e3 := (rt_n p q (ratR.neg ratR.one) ratR.zero g4 r rp rq).trans d3
  have e4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (rt_n p q (ratR.neg ratR.one) ratR.zero g4 i h1 h2).trans (d4 i h1 h2 h3)
  generalize rt p q (ratR.neg ratR.one) ratR.zero g4 = g5 at e1 e2 e3 e4 ⊢
  have f1 := (shr_n r q (ratR.neg (ratR.mul b j)) g5 p pr).trans e1
  have f2 := (shr_n r q (ratR.neg (ratR.mul b j)) g5 q qr).trans e2
  have f3 := shr_p r q (ratR.neg (ratR.mul b j)) g5
  rw [e2, e3] at f3
  have f4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (shr_n r q (ratR.neg (ratR.mul b j)) g5 i h3).trans (e4 i h1 h2 h3)
  generalize shr r q (ratR.neg (ratR.mul b j)) g5 = g6 at f1 f2 f3 f4 ⊢
  have k1 := (shr_n r p (ratR.neg (ratR.mul a j)) g6 p pr).trans f1
  have k2 := (shr_n r p (ratR.neg (ratR.mul a j)) g6 q qr).trans f2
  have k3 := shr_p r p (ratR.neg (ratR.mul a j)) g6
  rw [f1, f3] at k3
  have k4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (shr_n r p (ratR.neg (ratR.mul a j)) g6 i h3).trans (f4 i h1 h2 h3)
  generalize shr r p (ratR.neg (ratR.mul a j)) g6 = g7 at k1 k2 k3 k4 ⊢
  have l1 := (shr_n q r b g7 p pq).trans k1
  have l2 := shr_p q r b g7
  rw [k2, k3] at l2
  have l3 := (shr_n q r b g7 r rq).trans k3
  have l4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (shr_n q r b g7 i h2).trans (k4 i h1 h2 h3)
  generalize shr q r b g7 = g8 at l1 l2 l3 l4 ⊢
  have m1 := shr_p p r a g8
  rw [l1, l3] at m1
  have m2 := (shr_n p r a g8 q qp).trans l2
  have m3 := (shr_n p r a g8 r rp).trans l3
  have m4 := fun i (h1 : i ≠ p) (h2 : i ≠ q) (h3 : i ≠ r) => (shr_n p r a g8 i h1).trans (l4 i h1 h2 h3)
  generalize shr p r a g8 = g9 at m1 m2 m3 m4 ⊢
  -- the relation
  have R : ∀ u v c : Q, u = ratR.add v (ratR.mul c (ratR.add ratR.one (ratR.neg (ratR.mul j (ratR.add ratR.one (ratR.add (ratR.mul a a) (ratR.mul b b))))))) → u = v := fun u v c h => by
    rw [h, hj]
    lib_ring
  cases Nat.decEq i p with
  | isTrue h =>
    subst h
    rw [m1, ht_p]
    refine R _ _ (ratR.mul (ratR.add a a) (f r)) ?_
    unfold dt
    lib_ring
  | isFalse h1 =>
    cases Nat.decEq i q with
    | isTrue h =>
      subst h
      rw [m2, ht_q p i r a b j h1]
      refine R _ _ (ratR.mul (ratR.add b b) (f r)) ?_
      unfold dt
      lib_ring
    | isFalse h2 =>
      cases Nat.decEq i r with
      | isTrue h =>
        subst h
        rw [m3, ht_r p q i a b j h1 h2]
        refine R _ _ (ratR.add (f i) (f i)) ?_
        unfold dt
        lib_ring
      | isFalse h3 =>
        rw [m4 i h1 h2 h3, ht_n p q r a b j f i h1 h2 h3]

variable (n : Nat) (hp : p < n) (hq : q < n) (hr : r < n)
include pq pr qr hj hp hq hr

/-- **the half turn keeps the pivots** -/
theorem ht_inv : Inv n (ht p q r a b j) := by
  have qp : q ≠ p := fun e => pq e.symm
  have rp : r ≠ p := fun e => pr e.symm
  have rq : r ≠ q := fun e => qr e.symm
  refine inv_x n _ _ ?_ (fun f i _ => st_ht p q r a b j pq pr qr hj f i)
  have w1 := inv_c n (shr q r (ratR.neg b)) _ (shear n q r _ qr hq hr) (shear n p r (ratR.neg a) pr hp hr)
  have w2 := inv_c n (shr r p (ratR.mul a j)) _ (shear n r p _ rp hr hp) w1
  have w3 := inv_c n (shr r q (ratR.mul b j)) _ (shear n r q _ rq hr hq) w2
  have w4 := inv_c n (rt p q (ratR.neg ratR.one) ratR.zero) _ (rotm n p q pq hp hq) w3
  have w5 := inv_c n (shr r q (ratR.neg (ratR.mul b j))) _ (shear n r q _ rq hr hq) w4
  have w6 := inv_c n (shr r p (ratR.neg (ratR.mul a j))) _ (shear n r p _ rp hr hp) w5
  have w7 := inv_c n (shr q r b) _ (shear n q r b qr hq hr) w6
  have w8 := inv_c n (shr p r a) _ (shear n p r a pr hp hr) w7
  exact w8

omit pq pr qr hj hp hq hr in
theorem su_p (t : Q) (h : q < n) : su n (fun l => pick t ratR.zero (Nat.decEq l q)) = t := by
  have e := su_1 t (fun _ => ratR.one) q n h
  rw [ratR.mul_comm t ratR.one, ratR.one_mul] at e
  refine Eq.trans (su_ext n _ _ (fun l _ => ?_)) e
  generalize pick t ratR.zero (Nat.decEq l q) = x
  lib_ring

/-- **the half turn keeps the sum of the squares** -/
theorem ht_su (f : Nat → Q) : su n (fun l => ratR.mul (ht p q r a b j f l) (ht p q r a b j f l)) = su n (fun l => ratR.mul (f l) (f l)) := by
  have qp : q ≠ p := fun e => pq e.symm
  have rp : r ≠ p := fun e => pr e.symm
  have rq : r ≠ q := fun e => qr e.symm
  have e : ∀ l, l < n → ratR.mul (ht p q r a b j f l) (ht p q r a b j f l) = ratR.add (ratR.add (ratR.add (ratR.mul (f l) (f l))
      (pick (ratR.add (ratR.mul (ht p q r a b j f p) (ht p q r a b j f p)) (ratR.neg (ratR.mul (f p) (f p)))) ratR.zero (Nat.decEq l p)))
      (pick (ratR.add (ratR.mul (ht p q r a b j f q) (ht p q r a b j f q)) (ratR.neg (ratR.mul (f q) (f q)))) ratR.zero (Nat.decEq l q)))
      (pick (ratR.add (ratR.mul (ht p q r a b j f r) (ht p q r a b j f r)) (ratR.neg (ratR.mul (f r) (f r)))) ratR.zero (Nat.decEq l r)) := fun l _ => by
    cases Nat.decEq l p with
    | isTrue h =>
      subst h
      rw [pick_f _ _ pq (Nat.decEq l q), pick_f _ _ pr (Nat.decEq l r)]
      show _ = ratR.add (ratR.add (ratR.add _ _) ratR.zero) ratR.zero
      generalize ht l q r a b j f l = x
      show ratR.mul x x = ratR.add (ratR.add (ratR.add (ratR.mul (f l) (f l)) (ratR.add (ratR.mul x x) (ratR.neg (ratR.mul (f l) (f l))))) ratR.zero) ratR.zero
      lib_ring
    | isFalse h1 =>
      cases Nat.decEq l q with
      | isTrue h =>
        subst h
        rw [pick_f _ _ qr (Nat.decEq l r)]
        generalize ht p l r a b j f l = x
        show ratR.mul x x = ratR.add (ratR.add (ratR.add (ratR.mul (f l) (f l)) ratR.zero) (ratR.add (ratR.mul x x) (ratR.neg (ratR.mul (f l) (f l))))) ratR.zero
        lib_ring
      | isFalse h2 =>
        cases Nat.decEq l r with
        | isTrue h =>
          subst h
          generalize ht p q l a b j f l = x
          show ratR.mul x x = ratR.add (ratR.add (ratR.add (ratR.mul (f l) (f l)) ratR.zero) ratR.zero) (ratR.add (ratR.mul x x) (ratR.neg (ratR.mul (f l) (f l))))
          lib_ring
        | isFalse h3 =>
          rw [ht_n p q r a b j f l h1 h2 h3]
          show _ = ratR.add (ratR.add (ratR.add (ratR.mul (f l) (f l)) ratR.zero) ratR.zero) ratR.zero
          lib_ring
  rw [su_ext n _ _ e, su_add, su_add, su_add, su_p p n _ hp, su_p q n _ hq, su_p r n _ hr, ht_p, ht_q p q r a b j qp, ht_r p q r a b j rp rq]
  generalize su n (fun l => ratR.mul (f l) (f l)) = s
  have R : ∀ u v c : Q, u = ratR.add v (ratR.mul c (ratR.add ratR.one (ratR.neg (ratR.mul j (ratR.add ratR.one (ratR.add (ratR.mul a a) (ratR.mul b b))))))) → u = v := fun u v c h => by
    rw [h, hj]
    lib_ring
  refine R _ _ (ratR.neg (ratR.mul (ratR.add (ratR.add j j) (ratR.add j j)) (ratR.mul (ratR.add (ratR.add (ratR.mul a (f p)) (ratR.mul b (f q))) (f r)) (ratR.add (ratR.add (ratR.mul a (f p)) (ratR.mul b (f q))) (f r))))) ?_
  unfold dt
  lib_ring

end

/-! ## all links -/

section
variable {A : Type} (p q r : A → Nat) (a b j : Q)

/-- the half turns at the links of a list -/
def al : List A → (Nat → Q) → Nat → Q
  | [], f => f
  | c :: L, f => ht (p c) (q c) (r c) a b j (al L f)

/-- no link twice -/
def Nd : List A → Prop
  | [] => True
  | c :: L => ¬ c ∈ L ∧ Nd L

theorem al_n (f : Nat → Q) (i : Nat) : ∀ L : List A, (∀ c, c ∈ L → i ≠ p c ∧ i ≠ q c ∧ i ≠ r c) → al p q r a b j L f i = f i
  | [], _ => rfl
  | c :: L, h => (ht_n _ _ _ a b j _ i (h c (List.Mem.head _)).1 (h c (List.Mem.head _)).2.1 (h c (List.Mem.head _)).2.2).trans (al_n f i L (fun d hd => h d (List.Mem.tail _ hd)))

variable (hpq : ∀ c d, p c ≠ q d) (hpr : ∀ c d, p c ≠ r d) (hqr : ∀ c d, q c ≠ r d) (ip : ∀ c d, p c = p d → c = d) (iq : ∀ c d, q c = q d → c = d) (ir : ∀ c d, r c = r d → c = d)
include hpq hpr hqr ip iq ir

/-- the three numbers of a link which is not in the list -/
theorem al_out (f : Nat → Q) (L : List A) (c : A) (h : ¬ c ∈ L) : al p q r a b j L f (p c) = f (p c) ∧ al p q r a b j L f (q c) = f (q c) ∧ al p q r a b j L f (r c) = f (r c) :=
  ⟨al_n p q r a b j f _ L (fun d hd => ⟨fun e => h (ip c d e ▸ hd), hpq c d, hpr c d⟩), al_n p q r a b j f _ L (fun d hd => ⟨fun e => hpq d c e.symm, fun e => h (iq c d e ▸ hd), hqr c d⟩),
    al_n p q r a b j f _ L (fun d hd => ⟨fun e => hpr d c e.symm, fun e => hqr d c e.symm, fun e => h (ir c d e ▸ hd)⟩)⟩

/-- **the three numbers of a link of the list** -/
theorem al_in (f : Nat → Q) : ∀ (L : List A), Nd L → ∀ c, c ∈ L →
    al p q r a b j L f (p c) = ratR.add (ratR.mul a (dt a b j (f (p c)) (f (q c)) (f (r c)))) (ratR.neg (f (p c))) ∧
    al p q r a b j L f (q c) = ratR.add (ratR.mul b (dt a b j (f (p c)) (f (q c)) (f (r c)))) (ratR.neg (f (q c))) ∧
    al p q r a b j L f (r c) = ratR.add (dt a b j (f (p c)) (f (q c)) (f (r c))) (ratR.neg (f (r c)))
  | [], _, c, h => nomatch h
  | d :: L, n, c, h => by
    cases h with
    | head =>
      obtain ⟨o1, o2, o3⟩ := al_out p q r a b j hpq hpr hqr ip iq ir f L _ n.1
      refine ⟨(ht_p _ _ _ a b j _).trans ?_, (ht_q _ _ _ a b j (fun e => hpq _ _ e.symm) _).trans ?_, (ht_r _ _ _ a b j (fun e => hpr _ _ e.symm) (fun e => hqr _ _ e.symm) _).trans ?_⟩ <;> rw [o1, o2, o3]
    | tail _ h' =>
      have ne : c ≠ d := fun e => n.1 (e ▸ h')
      obtain ⟨o1, o2, o3⟩ := al_in f L n.2 c h'
      exact ⟨(ht_n _ _ _ a b j _ _ (fun e => ne (ip c d e)) (hpq c d) (hpr c d)).trans o1, (ht_n _ _ _ a b j _ _ (fun e => hpq d c e.symm) (fun e => ne (iq c d e)) (hqr c d)).trans o2,
        (ht_n _ _ _ a b j _ _ (fun e => hpr d c e.symm) (fun e => hqr d c e.symm) (fun e => ne (ir c d e))).trans o3⟩

variable (n : Nat) (hp : ∀ c, p c < n) (hq : ∀ c, q c < n) (hr : ∀ c, r c < n) (hj : ratR.mul j (ratR.add ratR.one (ratR.add (ratR.mul a a) (ratR.mul b b))) = ratR.one)

omit ip iq ir in
include hp hq hr hj in
/-- **all links together keep the pivots** -/
theorem al_inv : ∀ L : List A, Inv n (al p q r a b j L)
  | [] => fun D _ hD => ⟨D, hD, rfl⟩
  | c :: L => by
    have w := inv_c n (ht (p c) (q c) (r c) a b j) _ (ht_inv (p c) (q c) (r c) a b j (hpq c c) (hpr c c) (hqr c c) hj n (hp c) (hq c) (hr c)) (al_inv L)
    exact w

omit ip iq ir in
include hp hq hr hj in
/-- **and the length** -/
theorem al_su (f : Nat → Q) : ∀ L : List A, su n (fun l => ratR.mul (al p q r a b j L f l) (al p q r a b j L f l)) = su n (fun l => ratR.mul (f l) (f l))
  | [] => rfl
  | c :: L => (ht_su (p c) (q c) (r c) a b j (hpq c c) (hpr c c) (hqr c c) hj n (hp c) (hq c) (hr c) (al p q r a b j L f)).trans (al_su f L)

end

end HalfTurn
#print axioms HalfTurn.ht_p
#print axioms HalfTurn.ht_q
#print axioms HalfTurn.ht_r
#print axioms HalfTurn.ht_n
#print axioms HalfTurn.st_ht
#print axioms HalfTurn.ht_inv
#print axioms HalfTurn.su_p
#print axioms HalfTurn.ht_su
#print axioms HalfTurn.al_n
#print axioms HalfTurn.al_out
#print axioms HalfTurn.al_in
#print axioms HalfTurn.al_inv
#print axioms HalfTurn.al_su
