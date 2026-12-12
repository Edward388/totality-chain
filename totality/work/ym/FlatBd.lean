/-
  ym/FlatBd — T27, cycle 76 (two-sided area law, step 2): the flat surface bounds the loop, link by link, mod 2.
    lpeq                  Boolean equality of links
    mS ℓ                  Σ_{v ∈ FV} #{occurrences of ℓ among the four links of the plaquette (v, 0, 1)}
    mW ℓ                  #{occurrences of ℓ in the R×T loop}
    flat_bd               parity (mS ℓ) = parity (mW ℓ) for every link ℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.FlatCnt

namespace FlatBd

open YMChain StrongZ2 LatEnc LatList PlaqCert LoopCert BoxPlaq BoxDeg VertCnt PairSum PlaqDot FlatCnt MinArea S2cFinal AnimalSum

def lpeq (a b : List Nat × Nat) : Bool := lbeq a.1 b.1 && (a.2 == b.2)

def sumV (f : List Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | v :: l => f v + sumV f l

def mS (n k R T : Nat) (r : List Nat) (ℓ : List Nat × Nat) : Nat :=
  sumV (fun v => cntL (fun m => lpeq m ℓ) (plL v 0 1)) (FV n k R T r)

def mW (R T : Nat) (r : List Nat) (ℓ : List Nat × Nat) : Nat := cntL (fun m => lpeq m ℓ) (loopL R T r)

theorem sumV_add (f g : List Nat → Nat) : ∀ l, sumV (fun v => f v + g v) l = sumV f l + sumV g l
  | [] => rfl
  | v :: l => by
    show (f v + g v) + sumV _ l = (f v + sumV f l) + (g v + sumV g l)
    rw [sumV_add f g l]; generalize f v = a; generalize g v = b; generalize sumV f l = c; generalize sumV g l = d; lib_nat

theorem sumV_ib (p : List Nat → Bool) : ∀ l, sumV (fun v => ib (p v)) l = cntL p l
  | [] => rfl
  | v :: l => by show ib (p v) + sumV _ l = (if p v = true then 1 else 0) + cntL p l; rw [sumV_ib p l]; rfl

theorem sumV_ext (f g : List Nat → Nat) (h : ∀ v, f v = g v) : ∀ l, sumV f l = sumV g l
  | [] => rfl
  | v :: l => by show f v + sumV f l = g v + sumV g l; rw [h v, sumV_ext f g h l]

/-- the four-term expansion of the occurrences of ℓ = (u, λ) in plL v 0 1. -/
theorem occ (u : List Nat) (lam : Nat) (v : List Nat) :
    cntL (fun m => lpeq m (u, lam)) (plL v 0 1) =
      (ib (lbeq v u && (0 == lam)) + ib (lbeq (shiftC v 1) u && (0 == lam))) +
      (ib (lbeq v u && (1 == lam)) + ib (lbeq (shiftC v 0) u && (1 == lam))) := by
  show ib (lbeq v u && (0 == lam)) + (ib (lbeq (shiftC v 1) u && (0 == lam)) + (ib (lbeq v u && (1 == lam)) +
    (ib (lbeq (shiftC v 0) u && (1 == lam)) + 0))) = _
  generalize ib (lbeq v u && (0 == lam)) = a; generalize ib (lbeq (shiftC v 1) u && (0 == lam)) = b
  generalize ib (lbeq v u && (1 == lam)) = c; generalize ib (lbeq (shiftC v 0) u && (1 == lam)) = d
  lib_nat

theorem lbeq_symm : ∀ u v : List Nat, lbeq u v = lbeq v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: u, b :: v => by
    show ((a == b) && lbeq u v) = ((b == a) && lbeq v u)
    rw [lbeq_symm u v, beq_comm' a b]
where
  beq_comm' : ∀ a b : Nat, (a == b) = (b == a)
    | 0, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, 0 => rfl
    | a + 1, b + 1 => beq_comm' a b

theorem sumV_ext_mem (f g : List Nat → Nat) : ∀ l, (∀ v, memL v l → f v = g v) → sumV f l = sumV g l
  | [], _ => rfl
  | v :: l, h => by
    show f v + sumV f l = g v + sumV g l
    rw [h v (Or.inl rfl), sumV_ext_mem f g l (fun w hw => h w (Or.inr hw))]

theorem sumV_zero : ∀ l : List (List Nat), sumV (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => by show 0 + sumV _ l = 0; rw [sumV_zero l]

theorem FV_form (n k R T : Nat) (r : List Nat) (v : List Nat) (h : memL v (FV n k R T r)) : ∃ a b c, v = a :: b :: c := by
  obtain ⟨x, y, e, _, _⟩ := isF_form R T r v (mem_filt_inv _ v _ h).2
  exact ⟨x, y, r, e⟩

/-- the ≤-ladder: ble (a+1) T = ble (a+2) T ∨ T = a + 1, exclusively. -/
theorem ladder : ∀ a T : Nat, Nat.ble (a + 1) T = (Nat.ble (a + 2) T || (T == a + 1)) ∧ (Nat.ble (a + 2) T && (T == a + 1)) = false
  | _, 0 => ⟨rfl, rfl⟩
  | 0, T + 1 => by
    cases T with
    | zero => exact ⟨rfl, rfl⟩
    | succ T => exact ⟨rfl, rfl⟩
  | a + 1, T + 1 => ladder a T

theorem cnt_line (x : Nat) (c : Bool) (R : Nat) : cntL (fun x' => (x' == x) && c) (upto R) = ib (Nat.ble (x + 1) R && c) := by
  cases c
  · rw [cntL_false _ (fun x' => by cases (x' == x) <;> rfl)]
    cases Nat.ble (x + 1) R <;> rfl
  · rw [cntL_ext_mem' (fun x' => (x' == x) && true) (fun x' => x' == x) (upto R) (fun x' => by cases (x' == x) <;> rfl)]
    rcases Nat.lt_or_ge x R with l | g
    · rw [cnt_upto_eq x R l, ble_of_le _ _ l]; rfl
    · rw [cnt_upto_zero x R g, show Nat.ble (x + 1) R = false from Bool.of_not_eq_true (fun c => Nat.lt_irrefl x (Nat.le_trans (Box3Area.ble_le _ _ c) g))]; rfl
where
  cntL_ext_mem' (p q : Nat → Bool) : ∀ l : List Nat, (∀ a, p a = q a) → cntL p l = cntL q l
    | [], _ => rfl
    | a :: l, h => by
      show (if p a = true then 1 else 0) + cntL p l = (if q a = true then 1 else 0) + cntL q l
      rw [h a, cntL_ext_mem' p q l h]

theorem ib_and_true (b : Bool) : ib (b && true) = ib b := by cases b <;> rfl
theorem ib_and_false (b : Bool) : ib (b && false) = 0 := by cases b <;> rfl

theorem cntL_ext (p q : List Nat × Nat → Bool) (h : ∀ a, p a = q a) : ∀ l, cntL p l = cntL q l
  | [] => rfl
  | a :: l => by
    show (if p a = true then 1 else 0) + cntL p l = (if q a = true then 1 else 0) + cntL q l
    rw [h a, cntL_ext p q h l]

theorem cntN_ext (p q : Nat → Bool) (h : ∀ a, p a = q a) : ∀ l, cntL p l = cntL q l
  | [] => rfl
  | a :: l => by
    show (if p a = true then 1 else 0) + cntL p l = (if q a = true then 1 else 0) + cntL q l
    rw [h a, cntN_ext p q h l]

section Box
variable (n k R T : Nat) (r : List Nat)

theorem mS_split (u : List Nat) (lam : Nat) :
    mS n k R T r (u, lam) =
      (sumV (fun v => ib (lbeq v u && (0 == lam))) (FV n k R T r) + sumV (fun v => ib (lbeq (shiftC v 1) u && (0 == lam))) (FV n k R T r)) +
      (sumV (fun v => ib (lbeq v u && (1 == lam))) (FV n k R T r) + sumV (fun v => ib (lbeq (shiftC v 0) u && (1 == lam))) (FV n k R T r)) := by
  show sumV (fun v => cntL (fun m => lpeq m (u, lam)) (plL v 0 1)) (FV n k R T r) = _
  rw [sumV_ext _ _ (occ u lam), sumV_add, sumV_add, sumV_add]

theorem base_cnt (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (u : List Nat) : sumV (fun v => ib (lbeq v u)) (FV n k R T r) = ib (isF R T r u) := by
  rw [sumV_ib]; exact cnt_FV n k R T r hR hT hr hrv u

theorem sh1_succ (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (x y : Nat) (w : List Nat) :
    sumV (fun v => ib (lbeq (shiftC v 1) (x :: (y + 1) :: w))) (FV n k R T r) = ib (isF R T r (x :: y :: w)) := by
  rw [sumV_ext_mem _ (fun v => ib (lbeq v (x :: y :: w))) _ (fun v hv => by
    obtain ⟨a, b, c, e⟩ := FV_form n k R T r v hv
    rw [e]; rfl)]
  exact base_cnt n k R T r hR hT hr hrv _

theorem sh1_zero (x : Nat) (w : List Nat) : sumV (fun v => ib (lbeq (shiftC v 1) (x :: 0 :: w))) (FV n k R T r) = 0 := by
  rw [sumV_ext_mem _ (fun _ => 0) _ (fun v hv => by
    obtain ⟨a, b, c, e⟩ := FV_form n k R T r v hv
    rw [e]; show ib ((a == x) && ((b + 1 == 0) && lbeq c w)) = 0
    cases (a == x) <;> rfl)]
  exact sumV_zero _

theorem sh0_succ (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (x y : Nat) (w : List Nat) :
    sumV (fun v => ib (lbeq (shiftC v 0) ((x + 1) :: y :: w))) (FV n k R T r) = ib (isF R T r (x :: y :: w)) := by
  rw [sumV_ext_mem _ (fun v => ib (lbeq v (x :: y :: w))) _ (fun v hv => by
    obtain ⟨a, b, c, e⟩ := FV_form n k R T r v hv
    rw [e]; rfl)]
  exact base_cnt n k R T r hR hT hr hrv _

theorem sh0_zero (y : Nat) (w : List Nat) : sumV (fun v => ib (lbeq (shiftC v 0) (0 :: y :: w))) (FV n k R T r) = 0 := by
  rw [sumV_ext_mem _ (fun _ => 0) _ (fun v hv => by
    obtain ⟨a, b, c, e⟩ := FV_form n k R T r v hv
    rw [e]; rfl)]
  exact sumV_zero _

end Box

theorem mW_split (R T : Nat) (r : List Nat) (ℓ : List Nat × Nat) :
    mW R T r ℓ = (cntL (fun x' => lpeq (x' :: 0 :: r, 0) ℓ) (upto R) + cntL (fun x' => lpeq (x' :: T :: r, 0) ℓ) (upto R)) +
      (cntL (fun y' => lpeq (0 :: y' :: r, 1) ℓ) (upto T) + cntL (fun y' => lpeq (R :: y' :: r, 1) ℓ) (upto T)) := by
  show cntL _ (((upto R).map _ ++ (upto R).map _) ++ ((upto T).map _ ++ (upto T).map _)) = _
  rw [cntL_append, cntL_append, cntL_append, cntL_map, cntL_map, cntL_map, cntL_map]

theorem row0 (R x y c : Nat) (w r : List Nat) (lam : Nat) :
    cntL (fun x' => lpeq (x' :: c :: r, lam) (x :: y :: w, 0)) (upto R) = ib (Nat.ble (x + 1) R && ((c == y) && (lbeq r w && (lam == 0)))) := by
  rw [cntN_ext _ (fun x' => (x' == x) && ((c == y) && (lbeq r w && (lam == 0)))) (fun x' => by
    show (((x' == x) && ((c == y) && lbeq r w)) && (lam == 0)) = _
    cases (x' == x) <;> cases (c == y) <;> cases lbeq r w <;> rfl)]
  exact cnt_line x _ R

theorem col1 (T x y c : Nat) (w r : List Nat) (lam : Nat) :
    cntL (fun y' => lpeq (c :: y' :: r, lam) (x :: y :: w, 1)) (upto T) = ib (Nat.ble (y + 1) T && ((c == x) && (lbeq r w && (lam == 1)))) := by
  rw [cntN_ext _ (fun y' => (y' == y) && ((c == x) && (lbeq r w && (lam == 1)))) (fun y' => by
    show (((c == x) && ((y' == y) && lbeq r w)) && (lam == 1)) = _
    cases (y' == y) <;> cases (c == x) <;> cases lbeq r w <;> rfl)]
  exact cnt_line y _ T

theorem sumV_andc (p : List Nat → Bool) (c : Bool) : ∀ l, sumV (fun v => ib (p v && c)) l = ib c * sumV (fun v => ib (p v)) l := by
  intro l
  cases c
  · rw [sumV_ext _ (fun _ => 0) (fun v => ib_and_false _), sumV_zero]; exact (Nat.zero_mul _).symm
  · rw [sumV_ext _ (fun v => ib (p v)) (fun v => ib_and_true _)]; exact (Nat.one_mul _).symm

theorem cntN_zero (p : Nat → Bool) (h : ∀ a, p a = false) : ∀ l, cntL p l = 0
  | [] => rfl
  | a :: l => by
    show (if p a = true then 1 else 0) + cntL p l = 0
    rw [h a, cntN_zero p h l]; rfl

theorem ladder' (a T : Nat) : Nat.ble (a + 1) T = (Nat.ble (a + 1 + 1) T || (T == a + 1)) ∧ (Nat.ble (a + 1 + 1) T && (T == a + 1)) = false :=
  ladder a T

section Main
variable (n k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)

/-- horizontal links. -/
theorem bd0 (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (x y : Nat) (w : List Nat) :
    parity (mS n k R T r (x :: y :: w, 0)) = parity (mW R T r (x :: y :: w, 0)) := by
  rw [mS_split, mW_split, sumV_andc, sumV_andc, sumV_andc, sumV_andc, base_cnt n k R T r hR hT hr hrv,
    row0 R x y 0 w r 0, row0 R x y T w r 0,
    cntN_zero (fun y' => lpeq (0 :: y' :: r, 1) (x :: y :: w, 0)) (fun y' => by
      show (lbeq (0 :: y' :: r) (x :: y :: w) && false) = false; cases lbeq (0 :: y' :: r) (x :: y :: w) <;> rfl),
    cntN_zero (fun y' => lpeq (R :: y' :: r, 1) (x :: y :: w, 0)) (fun y' => by
      show (lbeq (R :: y' :: r) (x :: y :: w) && false) = false; cases lbeq (R :: y' :: r) (x :: y :: w) <;> rfl)]
  show parity ((1 * ib (isF R T r (x :: y :: w)) + 1 * sumV (fun v => ib (lbeq (shiftC v 1) (x :: y :: w))) (FV n k R T r)) + (0 * _ + 0 * _)) =
    parity ((ib (Nat.ble (x + 1) R && ((0 == y) && (lbeq r w && true))) + ib (Nat.ble (x + 1) R && ((T == y) && (lbeq r w && true)))) + (0 + 0))
  rw [Nat.zero_mul, Nat.zero_mul, Nat.one_mul, Nat.one_mul]
  show parity ((ib (Nat.ble (x + 1) R && (Nat.ble (y + 1) T && lbeq w r)) + sumV _ (FV n k R T r)) + (0 + 0)) = _
  rw [lbeq_symm w r]
  cases y with
  | zero =>
    rw [sh1_zero]
    cases T with
    | zero => cases Nat.ble (x + 1) R <;> cases lbeq r w <;> rfl
    | succ T' => cases Nat.ble (x + 1) R <;> cases lbeq r w <;> rfl
  | succ y0 =>
    rw [sh1_succ n k R T r hR hT hr hrv]
    show parity ((ib (Nat.ble (x + 1) R && (Nat.ble (y0 + 1 + 1) T && lbeq r w)) + ib (Nat.ble (x + 1) R && (Nat.ble (y0 + 1) T && lbeq w r))) + (0 + 0)) =
      parity ((ib (Nat.ble (x + 1) R && (false && (lbeq r w && true))) + ib (Nat.ble (x + 1) R && ((T == y0 + 1) && (lbeq r w && true)))) + (0 + 0))
    obtain ⟨l1, l2⟩ := ladder' y0 T
    rw [l1, lbeq_symm w r]
    generalize Nat.ble (y0 + 1 + 1) T = b1 at l2 ⊢
    generalize (T == y0 + 1) = b2 at l2 ⊢
    cases b1 <;> cases b2 <;> cases Nat.ble (x + 1) R <;> cases lbeq r w <;> first | rfl | exact absurd l2 (fun c => Bool.noConfusion c)

/-- vertical links. -/
theorem bd1 (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (x y : Nat) (w : List Nat) :
    parity (mS n k R T r (x :: y :: w, 1)) = parity (mW R T r (x :: y :: w, 1)) := by
  rw [mS_split, mW_split, sumV_andc, sumV_andc, sumV_andc, sumV_andc, base_cnt n k R T r hR hT hr hrv,
    col1 T x y 0 w r 1, col1 T x y R w r 1,
    cntN_zero (fun x' => lpeq (x' :: 0 :: r, 0) (x :: y :: w, 1)) (fun x' => by
      show (lbeq (x' :: 0 :: r) (x :: y :: w) && false) = false; cases lbeq (x' :: 0 :: r) (x :: y :: w) <;> rfl),
    cntN_zero (fun x' => lpeq (x' :: T :: r, 0) (x :: y :: w, 1)) (fun x' => by
      show (lbeq (x' :: T :: r) (x :: y :: w) && false) = false; cases lbeq (x' :: T :: r) (x :: y :: w) <;> rfl)]
  show parity ((0 * _ + 0 * _) + (1 * ib (isF R T r (x :: y :: w)) + 1 * sumV (fun v => ib (lbeq (shiftC v 0) (x :: y :: w))) (FV n k R T r))) =
    parity ((0 + 0) + (ib (Nat.ble (y + 1) T && ((0 == x) && (lbeq r w && true))) + ib (Nat.ble (y + 1) T && ((R == x) && (lbeq r w && true)))))
  rw [Nat.zero_mul, Nat.zero_mul, Nat.one_mul, Nat.one_mul]
  show parity ((0 + 0) + (ib (Nat.ble (x + 1) R && (Nat.ble (y + 1) T && lbeq w r)) + sumV _ (FV n k R T r))) = _
  rw [lbeq_symm w r]
  cases x with
  | zero =>
    rw [sh0_zero]
    cases R with
    | zero => cases Nat.ble (y + 1) T <;> cases lbeq r w <;> rfl
    | succ R' => cases Nat.ble (y + 1) T <;> cases lbeq r w <;> rfl
  | succ x0 =>
    rw [sh0_succ n k R T r hR hT hr hrv]
    show parity ((0 + 0) + (ib (Nat.ble (x0 + 1 + 1) R && (Nat.ble (y + 1) T && lbeq r w)) + ib (Nat.ble (x0 + 1) R && (Nat.ble (y + 1) T && lbeq w r)))) =
      parity ((0 + 0) + (ib (Nat.ble (y + 1) T && (false && (lbeq r w && true))) + ib (Nat.ble (y + 1) T && ((R == x0 + 1) && (lbeq r w && true)))))
    obtain ⟨l1, l2⟩ := ladder' x0 R
    rw [l1, lbeq_symm w r]
    generalize Nat.ble (x0 + 1 + 1) R = b1 at l2 ⊢
    generalize (R == x0 + 1) = b2 at l2 ⊢
    cases b1 <;> cases b2 <;> cases Nat.ble (y + 1) T <;> cases lbeq r w <;> first | rfl | exact absurd l2 (fun c => Bool.noConfusion c)

end Main

theorem lbeq_long_short (a b : Nat) (c u : List Nat) (hu : u.length + 1 ≤ 2) : lbeq (a :: b :: c) u = false := by
  match u, hu with
  | [], _ => rfl
  | [x], _ => show ((a == x) && lbeq (b :: c) []) = false; cases (a == x) <;> rfl
  | _ :: _ :: _, h => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)) (fun c => nomatch c)

theorem mS_short (n k R T : Nat) (r : List Nat) (u : List Nat) (hu : u.length + 1 ≤ 2) (lam : Nat) : mS n k R T r (u, lam) = 0 := by
  rw [mS_split]
  have z : ∀ (f : List Nat → List Nat) (hf : ∀ a b c, ∃ a' b' c', f (a :: b :: c) = a' :: b' :: c') (c : Bool),
      sumV (fun v => ib (lbeq (f v) u && c)) (FV n k R T r) = 0 := by
    intro f hf c
    rw [sumV_ext_mem _ (fun _ => 0) _ (fun v hv => by
      obtain ⟨a, b, w, e⟩ := FV_form n k R T r v hv
      obtain ⟨a', b', c', e'⟩ := hf a b w
      rw [e, e', lbeq_long_short a' b' c' u hu]; rfl), sumV_zero]
  rw [z (fun v => v) (fun a b c => ⟨a, b, c, rfl⟩), z (fun v => shiftC v 1) (fun a b c => ⟨a, b + 1, c, rfl⟩),
    z (fun v => v) (fun a b c => ⟨a, b, c, rfl⟩), z (fun v => shiftC v 0) (fun a b c => ⟨a + 1, b, c, rfl⟩)]

theorem mW_short (R T : Nat) (r : List Nat) (u : List Nat) (hu : u.length + 1 ≤ 2) (lam : Nat) : mW R T r (u, lam) = 0 := by
  rw [mW_split]
  have z : ∀ (g : Nat → List Nat × Nat) (hg : ∀ i, ∃ a b c, (g i).1 = a :: b :: c) (M : Nat),
      cntL (fun i => lpeq (g i) (u, lam)) (upto M) = 0 := by
    intro g hg M
    exact cntN_zero _ (fun i => by
      obtain ⟨a, b, c, e⟩ := hg i
      show (lbeq (g i).1 u && ((g i).2 == lam)) = false
      rw [e, lbeq_long_short a b c u hu]; rfl) _
  rw [z (fun x' => (x' :: 0 :: r, 0)) (fun i => ⟨i, 0, r, rfl⟩) R, z (fun x' => (x' :: T :: r, 0)) (fun i => ⟨i, T, r, rfl⟩) R,
    z (fun y' => (0 :: y' :: r, 1)) (fun i => ⟨0, i, r, rfl⟩) T, z (fun y' => (R :: y' :: r, 1)) (fun i => ⟨R, i, r, rfl⟩) T]

theorem mS_hi (n k R T : Nat) (r : List Nat) (u : List Nat) (m : Nat) : mS n k R T r (u, m + 2) = 0 := by
  rw [mS_split, sumV_andc, sumV_andc, sumV_andc, sumV_andc]
  show 0 * _ + 0 * _ + (0 * _ + 0 * _) = 0
  rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]

theorem mW_hi (R T : Nat) (r : List Nat) (u : List Nat) (m : Nat) : mW R T r (u, m + 2) = 0 := by
  rw [mW_split]
  have z : ∀ (g : Nat → List Nat × Nat) (hg : ∀ i, ((g i).2 == m + 2) = false) (M : Nat),
      cntL (fun i => lpeq (g i) (u, m + 2)) (upto M) = 0 := by
    intro g hg M
    exact cntN_zero _ (fun i => by
      show (lbeq (g i).1 u && ((g i).2 == m + 2)) = false
      rw [hg i]; cases lbeq (g i).1 u <;> rfl) _
  rw [z (fun x' => (x' :: 0 :: r, 0)) (fun _ => rfl) R, z (fun x' => (x' :: T :: r, 0)) (fun _ => rfl) R,
    z (fun y' => (0 :: y' :: r, 1)) (fun _ => rfl) T, z (fun y' => (R :: y' :: r, 1)) (fun _ => rfl) T]

/-- **The flat R×T surface bounds the loop mod 2, link by link.** -/
theorem flat_bd (n k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)
    (ℓ : List Nat × Nat) : parity (mS n k R T r ℓ) = parity (mW R T r ℓ) := by
  obtain ⟨u, lam⟩ := ℓ
  match u with
  | [] => rw [mS_short n k R T r [] (Nat.le_succ 1) lam, mW_short R T r [] (Nat.le_succ 1) lam]
  | [a] => rw [mS_short n k R T r [a] (Nat.le_refl 2) lam, mW_short R T r [a] (Nat.le_refl 2) lam]
  | x :: y :: w =>
    match lam with
    | 0 => exact bd0 n k R T r hR hT hr hrv x y w
    | 1 => exact bd1 n k R T r hR hT hr hrv x y w
    | m + 2 => rw [mS_hi, mW_hi]

end FlatBd

#print axioms FlatBd.lpeq
#print axioms FlatBd.sumV
#print axioms FlatBd.mS
#print axioms FlatBd.mW
#print axioms FlatBd.sumV_add
#print axioms FlatBd.sumV_ib
#print axioms FlatBd.sumV_ext
#print axioms FlatBd.occ
#print axioms FlatBd.lbeq_symm
#print axioms FlatBd.sumV_ext_mem
#print axioms FlatBd.sumV_zero
#print axioms FlatBd.FV_form
#print axioms FlatBd.ladder
#print axioms FlatBd.cnt_line
#print axioms FlatBd.ib_and_true
#print axioms FlatBd.ib_and_false
#print axioms FlatBd.cntL_ext
#print axioms FlatBd.cntN_ext
#print axioms FlatBd.mS_split
#print axioms FlatBd.base_cnt
#print axioms FlatBd.sh1_succ
#print axioms FlatBd.sh1_zero
#print axioms FlatBd.sh0_succ
#print axioms FlatBd.sh0_zero
#print axioms FlatBd.mW_split
#print axioms FlatBd.row0
#print axioms FlatBd.col1
#print axioms FlatBd.sumV_andc
#print axioms FlatBd.cntN_zero
#print axioms FlatBd.ladder'
#print axioms FlatBd.bd0
#print axioms FlatBd.bd1
#print axioms FlatBd.lbeq_long_short
#print axioms FlatBd.mS_short
#print axioms FlatBd.mW_short
#print axioms FlatBd.mS_hi
#print axioms FlatBd.mW_hi
#print axioms FlatBd.flat_bd
