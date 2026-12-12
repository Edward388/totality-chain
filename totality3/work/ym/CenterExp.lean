/-
  ym/CenterExp — T45, cycle 95 (Lad2-inst step 2): the center-graded polymer expansion and the area of polymers.

  Split each fluctuation f_i = e_i + o_i into a center-even part (unchanged when a link is shifted by z) and a
  center-odd part (sign (−1)^{P_i(l)} when link l is shifted); the loop observable χ has sign (−1)^{n(l)}.
    expand2        Π_{i∈A}(e_i + o_i) = Σ_{S ⊆ A} Π_{A∖S} e · Π_S o
    sign_prod      shifting link l multiplies Π_S o by (−1)^{(∂S)(l)}  (∂S = bdS P S)
    term_vanish    if n + ∂S is not even, Σ_x χ(x) Π_D e(x) Π_S o(x) = 0               (Center.odd_vanish)
    center_area    if every S with n + ∂S even has |S| ≥ m (RectLoop.rect_area: m = RT), then aW(A) = 0 whenever |A| < m
  This is the hypothesis hvan of AreaG.area_G (area of the double cover) for every finite group with a central z of
  order two acting by −1 on the loop representation — SU(2) subgroups such as 2I in the fundamental representation.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Center

namespace CenterExp

open YMChain LinkIntegral MaskSum Closure Factor Seeds Count Indep PosRatio Ratio Expand Poly Signed MeanZero
  LinkFactor FiniteRecChain StrongZ2 GKS Tail Degree AreaBound

variable {R : Type} (K : DetChain.CRing R) {G : Type}

def sg (b : Bool) (x : R) : R := if b = true then x else K.neg x

theorem neg_mul_neg (a b : R) : K.mul (K.neg a) (K.neg b) = K.mul a b := by
  rw [neg_mul' K, K.mul_comm a (K.neg b), neg_mul' K, neg_neg' K, K.mul_comm]

theorem sg_mul (a b : Bool) (x y : R) : sg K (a == b) (K.mul x y) = K.mul (sg K a x) (sg K b y) := by
  cases a <;> cases b
  · exact (neg_mul_neg K x y).symm
  · show K.neg (K.mul x y) = K.mul (K.neg x) y; rw [neg_mul' K]
  · show K.neg (K.mul x y) = K.mul x (K.neg y); rw [K.mul_comm x (K.neg y), neg_mul' K, K.mul_comm]
  · rfl

theorem sg_mul_l (b : Bool) (x y : R) : K.mul x (sg K b y) = sg K b (K.mul x y) := by
  cases b
  · show K.mul x (K.neg y) = K.neg (K.mul x y); rw [K.mul_comm x (K.neg y), neg_mul' K, K.mul_comm]
  · rfl

theorem nthN_zadd : ∀ (u v : List Nat) (l : Nat), nthN (zadd u v) l = nthN u l + nthN v l
  | [], v, l => (Nat.zero_add _).symm
  | _ :: _, [], 0 => rfl
  | _ :: _, [], _ + 1 => rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: u, _ :: v, l + 1 => nthN_zadd u v l

/-- **Even/odd polymer expansion.** -/
theorem expand2 (e o : Nat → List G → R) (x : List G) : ∀ (k : Nat) (M : List Bool),
    prodW K (fun i x => K.add (e i x) (o i x)) k M x
      = sumK K (fun S => if andB S M = S then K.mul (prodW K e k (andB M (notB S)) x) (prodW K o k S x) else K.zero)
          (bools M.length)
  | _, [] => by
    show K.one = K.add (if ([] : List Bool) = [] then K.mul (prodW K e _ [] x) (prodW K o _ [] x) else K.zero) K.zero
    rw [ip rfl, DetChain.add_zero']
    show K.one = K.mul K.one K.one
    rw [K.one_mul]
  | k, b :: M => by
    show K.mul (if b = true then K.add (e k x) (o k x) else K.one) (prodW K (fun i x => K.add (e i x) (o i x)) (k + 1) M x)
      = sumK K _ ((bools M.length).map (List.cons true) ++ (bools M.length).map (List.cons false))
    rw [expand2 e o x (k + 1) M, MaskSum.sumK_app, MaskSum.sumK_map, MaskSum.sumK_map]
    cases b with
    | true =>
      show K.mul (K.add (e k x) (o k x)) _ = _
      rw [K.mul_comm, K.distrib, K.mul_comm, K.mul_comm _ (o k x), mul_sumK, mul_sumK, K.add_comm]
      congr 1
      · refine sumK_ext K _ _ (fun S => ?_) _
        show _ = (if true :: andB S M = true :: S then
          K.mul (K.mul K.one (prodW K e (k + 1) (andB M (notB S)) x)) (K.mul (o k x) (prodW K o (k + 1) S x)) else K.zero)
        rw [GPerm.if_cons]
        by_cases h : andB S M = S
        · rw [ip h, ip h, K.one_mul, ← K.mul_assoc, K.mul_comm (o k x), K.mul_assoc]
        · rw [ineg h, ineg h, DetChain.mul_zero]
      · refine sumK_ext K _ _ (fun S => ?_) _
        show _ = (if false :: andB S M = false :: S then
          K.mul (K.mul (e k x) (prodW K e (k + 1) (andB M (notB S)) x)) (K.mul K.one (prodW K o (k + 1) S x)) else K.zero)
        rw [GPerm.if_cons]
        by_cases h : andB S M = S
        · rw [ip h, ip h, K.one_mul, K.mul_assoc]
        · rw [ineg h, ineg h, DetChain.mul_zero]
    | false =>
      show K.mul K.one _ = _
      rw [K.one_mul]
      have e1 : sumK K (fun S => if andB (true :: S) (false :: M) = true :: S then
          K.mul (prodW K e k (andB (false :: M) (notB (true :: S))) x) (prodW K o k (true :: S) x) else K.zero)
          (bools M.length) = K.zero :=
        (sumK_ext K _ _ (fun S => ineg (fun h => Bool.noConfusion (List.head_eq_of_cons_eq h))) _).trans (sum_zero K _)
      rw [e1, K.zero_add]
      refine sumK_ext K _ _ (fun S => ?_) _
      show _ = (if false :: andB S M = false :: S then
        K.mul (K.mul K.one (prodW K e (k + 1) (andB M (notB S)) x)) (K.mul K.one (prodW K o (k + 1) S x)) else K.zero)
      rw [GPerm.if_cons]
      by_cases h : andB S M = S
      · rw [ip h, ip h, K.one_mul, K.one_mul]
      · rw [ineg h, ineg h]

/-- **Sign of an odd product under a central link shift.** -/
theorem sign_prod (o : Nat → List G → R) (c c' : List G) (l : Nat) :
    ∀ (S : List Bool) (P : List (List Nat)) (k : Nat),
      (∀ i, o (k + i) c' = sg K (parity (nthN (nthL P i) l)) (o (k + i) c)) →
      prodW K o k S c' = sg K (parity (nthN (bdS P S) l)) (prodW K o k S c)
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | b :: S, [], k, ho => by
    have ih := sign_prod o c c' l S [] (k + 1) (fun i => by rw [Nat.succ_add]; exact ho (i + 1))
    have h0 : o k c' = o k c := ho 0
    show K.mul (if b = true then o k c' else K.one) (prodW K o (k + 1) S c') = K.mul (if b = true then o k c else K.one) (prodW K o (k + 1) S c)
    rw [ih, h0]
    rfl
  | b :: S, q :: P, k, ho => by
    have ih := sign_prod o c c' l S P (k + 1) (fun i => by rw [Nat.succ_add]; exact ho (i + 1))
    have h0 : o k c' = sg K (parity (nthN q l)) (o k c) := ho 0
    cases b with
    | true =>
      show K.mul (o k c') (prodW K o (k + 1) S c') = sg K (parity (nthN (zadd q (bdS P S)) l)) (K.mul (o k c) (prodW K o (k + 1) S c))
      rw [ih, h0, nthN_zadd, parity_add, sg_mul]
    | false =>
      show K.mul K.one (prodW K o (k + 1) S c') = sg K (parity (nthN (bdS P S) l)) (K.mul K.one (prodW K o (k + 1) S c))
      rw [K.one_mul, K.one_mul, ih]

theorem odd_link : ∀ v : List Nat, evenAll v = false → ∃ l, parity (nthN v l) = false
  | [], h => Bool.noConfusion h
  | a :: v, h => by
    cases e : parity a with
    | false => exact ⟨0, e⟩
    | true =>
      have h' : (parity a && evenAll v) = false := h
      rw [e, Bool.true_and] at h'
      obtain ⟨l, hl⟩ := odd_link v h'
      exact ⟨l + 1, hl⟩

theorem setG_long : ∀ (c : List G) (l : Nat) (g : G), c.length ≤ l → setG c l g = c
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | a :: c, l + 1, g, h => by
    show a :: setG c l g = a :: c
    rw [setG_long c l g (Nat.le_of_succ_le_succ h)]

theorem sum_zero_mem {A : Type} (F : A → R) : ∀ l : List A, (∀ a, memL a l → F a = K.zero) → sumK K F l = K.zero
  | [], _ => rfl
  | a :: l, h => by
    show K.add (F a) (sumK K F l) = K.zero
    rw [h a (Or.inl rfl), sum_zero_mem F l (fun b hb => h b (Or.inr hb)), K.zero_add]

/-- **Terms whose odd plaquettes do not span the loop vanish.** -/
theorem term_vanish [DecidableEq G] (O : ORing K) (els : List G) (hc : Complete K els) (zm zi : G → G)
    (h1 : ∀ g, zi (zm g) = g) (h2 : ∀ g, zm (zi g) = g) (g0 : G) (L : Nat) (n : List Nat) (P : List (List Nat))
    (e o : Nat → List G → R) (χ : List G → R)
    (he : ∀ i c l g, e i (setG c l (zm g)) = e i (setG c l g))
    (ho : ∀ i c l g, o i (setG c l (zm g)) = sg K (parity (nthN (nthL P i) l)) (o i (setG c l g)))
    (hχ : ∀ c l g, χ (setG c l (zm g)) = sg K (parity (nthN n l)) (χ (setG c l g)))
    (D S : List Bool) (hS : evenAll (zadd n (bdS P S)) = false) :
    sumK K (fun x => K.mul (χ x) (K.mul (prodW K e 0 D x) (prodW K o 0 S x))) (cfgs els L) = K.zero := by
  obtain ⟨l, hl⟩ := odd_link _ hS
  rw [nthN_zadd, parity_add] at hl
  have hodd : ∀ c g, K.mul (χ (setG c l (zm g))) (K.mul (prodW K e 0 D (setG c l (zm g))) (prodW K o 0 S (setG c l (zm g))))
      = K.neg (K.mul (χ (setG c l g)) (K.mul (prodW K e 0 D (setG c l g)) (prodW K o 0 S (setG c l g)))) := by
    intro c g
    have pe := sign_prod K e (setG c l g) (setG c l (zm g)) l D [] 0 (fun i => by rw [Nat.zero_add]; exact he i c l g)
    have po := sign_prod K o (setG c l g) (setG c l (zm g)) l S P 0 (fun i => by rw [Nat.zero_add]; exact ho i c l g)
    rw [hχ, pe, po]
    show K.mul (sg K (parity (nthN n l)) _) (K.mul (prodW K e 0 D (setG c l g)) (sg K (parity (nthN (bdS P S) l)) _)) = _
    rw [sg_mul_l, ← sg_mul, hl]
    rfl
  cases Nat.lt_or_ge l L with
  | inl hlt => exact Center.odd_vanish K O els hc zm zi h1 h2 L l hlt _ hodd
  | inr hge =>
    refine sum_zero_mem K _ _ (fun c hc' => ?_)
    have hlen := HaarFin.mem_cfgs_len els L c hc'
    have hs : ∀ g, setG c l g = c := fun g => setG_long c l g (by rw [hlen]; exact hge)
    have := hodd c g0
    rw [hs, hs] at this
    exact Center.neg_self_zero K O _ this

theorem prodW_ext (w w' : Nat → List G → R) (x : List G) (h : ∀ i, w i x = w' i x) :
    ∀ (k : Nat) (M : List Bool), prodW K w k M x = prodW K w' k M x
  | _, [] => rfl
  | k, b :: M => by
    show K.mul (if b = true then w k x else K.one) (prodW K w (k + 1) M x)
      = K.mul (if b = true then w' k x else K.one) (prodW K w' (k + 1) M x)
    rw [h k, prodW_ext w w' x h (k + 1) M]

/-- **Polymers smaller than the area vanish (center charge).** -/
theorem center_area [DecidableEq G] (O : ORing K) (els : List G) (hc : Complete K els) (zm zi : G → G)
    (h1 : ∀ g, zi (zm g) = g) (h2 : ∀ g, zm (zi g) = g) (g0 : G) (L : Nat) (n : List Nat) (P : List (List Nat))
    (f e o : Nat → List G → R) (χ : List G → R) (hf : ∀ i x, f i x = K.add (e i x) (o i x))
    (he : ∀ i c l g, e i (setG c l (zm g)) = e i (setG c l g))
    (ho : ∀ i c l g, o i (setG c l (zm g)) = sg K (parity (nthN (nthL P i) l)) (o i (setG c l g)))
    (hχ : ∀ c l g, χ (setG c l (zm g)) = sg K (parity (nthN n l)) (χ (setG c l g)))
    (m : Nat) (hm : ∀ S : List Bool, evenAll (zadd n (bdS P S)) = true → m ≤ cnt S)
    (A : List Bool) (hA : cnt A < m) :
    aW K els L f χ A = K.zero := by
  show sumK K (fun x => K.mul (χ x) (prodW K f 0 A x)) (cfgs els L) = K.zero
  have step : ∀ x, K.mul (χ x) (prodW K f 0 A x) = sumK K (fun S => if andB S A = S then
      K.mul (χ x) (K.mul (prodW K e 0 (andB A (notB S)) x) (prodW K o 0 S x)) else K.zero) (bools A.length) := by
    intro x
    rw [prodW_ext K f (fun i x => K.add (e i x) (o i x)) x (fun i => hf i x) 0 A, expand2, mul_sumK]
    refine sumK_ext K _ _ (fun S => ?_) _
    by_cases h : andB S A = S
    · rw [ip h, ip h]
    · rw [ineg h, ineg h, DetChain.mul_zero]
  rw [sumK_ext K _ _ step, sumK_swap]
  refine (sumK_ext K _ _ (fun S => ?_) _).trans (sum_zero K _)
  by_cases h : andB S A = S
  · rw [sumK_ext K _ _ (fun x => ip h)]
    have hev : evenAll (zadd n (bdS P S)) = false := by
      cases ev : evenAll (zadd n (bdS P S)) with
      | false => rfl
      | true =>
        have c1 := hm S ev
        have c2 := BallSize.cnt_andB_le S A
        rw [h] at c2
        exact absurd (Nat.lt_of_le_of_lt c1 (Nat.lt_of_le_of_lt c2 hA)) (Nat.lt_irrefl _)
    exact term_vanish K O els hc zm zi h1 h2 g0 L n P e o χ he ho hχ _ S hev
  · rw [sumK_ext K _ _ (fun x => ineg h)]
    exact sum_zero K _

end CenterExp

#print axioms CenterExp.expand2
#print axioms CenterExp.sign_prod
#print axioms CenterExp.term_vanish
#print axioms CenterExp.center_area
