/-
  T330 piece 2757. found/Pnp2757 -- W53s attack (a''), symmetric depth 2 with general weights, steps G2 and G3.
  The true-gate count of a weighted symmetric class is a binomial convolution in the numbers w, z of true and false
  inputs (skv_conv): SKV x F n k c = sum_i C(w, i) G F i k c C(z, tot k - i), using the true-input recursion of G
  (its definition) and the false-input recursion (Pnp2756.g_false). So a weighted symmetric circuit has the count
  form Tc of Pnp2752 with the class functions G F i k 0 (cntW_Tc), and the same Lucas periodicity argument applies:
  a symmetric depth-2 MOD_6 circuit with arbitrary weights in Z_6, whose classes all have fan-in tot k < 2^e and
  < 3^f, does not compute AND on 2^e 3^f + r inputs (sym_andW). Read the other way, some class has fan-in at least
  2^e or 3^f (found by the finite search of Pnp2754, sym_faninW). This is the depth-2 case of Pago (arXiv:2604.04760,
  Thm 3.1, original checked), proved here inside the chain.
    * conv_extB, conv_gd, conv_sv, cv1, skv_conv, toTc, cntW, cntW_Tc, toTc_bound, sym_andW, sym_faninW.
  CIC dependence: none.
-/
import found.Pnp2756
namespace Found.Pnp2757
set_option autoImplicit false
open LibBinom (C)
open LibVandermonde (conv shift)
open LibMod (md)
open Found.Pnp2749 (bv wt zr)
open Found.Pnp2751 (p2 p3)
open Found.Pnp2752 (Tc md_addc)
open Found.Pnp2756 (sv dec tot gd SKV G)

theorem conv_extB (g : Nat -> Nat) : forall (k : Nat) (f f' : Nat -> Nat), (forall i, i ≤ k -> f i = f' i) -> conv f g k = conv f' g k
  | 0, f, f', h => by show f 0 * g 0 = f' 0 * g 0; rw [h 0 (Nat.le_refl 0)]
  | k + 1, f, f', h => by
    show f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k = f' 0 * g (k + 1) + conv (fun i => f' (i + 1)) g k
    rw [h 0 (Nat.zero_le _), conv_extB g k _ _ (fun i hi => h (i + 1) (Nat.succ_le_succ hi))]

theorem conv_gd (k : Nat -> Nat) (v w : Nat) (A : Nat -> Nat) (g : Nat -> Nat) (K : Nat) :
    gd k v (conv (fun i => C w i * A i) g K) = conv (fun i => C w i * gd k v (A i)) g K := by
  unfold gd
  cases Nat.ble 1 (k v) with
  | true => rfl
  | false => exact (LibVandermonde.conv_zero_left g K _ (fun _ => rfl)).symm

theorem conv_sv (w : Nat) (B : Nat -> Nat -> Nat) (g : Nat -> Nat) (K : Nat) :
    sv (fun v => conv (fun i => C w i * B v i) g K) = conv (fun i => C w i * sv (fun v => B v i)) g K := by
  have hp : forall i, C w i * sv (fun v => B v i) =
      (((C w i * B 1 i + C w i * B 2 i) + C w i * B 3 i) + C w i * B 4 i) + C w i * B 5 i := fun i => by
    show C w i * (B 1 i + B 2 i + B 3 i + B 4 i + B 5 i) = _
    generalize C w i = a
    generalize B 1 i = b1
    generalize B 2 i = b2
    generalize B 3 i = b3
    generalize B 4 i = b4
    generalize B 5 i = b5
    lib_nat
  rw [LibVandermonde.conv_ext g K _ _ hp, LibVandermonde.conv_add, LibVandermonde.conv_add, LibVandermonde.conv_add,
    LibVandermonde.conv_add]
  rfl

theorem conv_svgd (k : Nat -> Nat) (w : Nat) (A : Nat -> Nat -> Nat) (g : Nat -> Nat) (K : Nat) :
    sv (fun v => gd k v (conv (fun i => C w i * A v i) g K)) = conv (fun i => C w i * sv (fun v => gd k v (A v i))) g K :=
  (Found.Pnp2756.sv_ext _ _ (fun v => conv_gd k v w (A v) g K)).trans (conv_sv w (fun v i => gd k v (A v i)) g K)

theorem cv1 (k : Nat -> Nat) (F : Nat -> Nat) (i c : Nat) :
    sv (fun v => gd k v (G F i (dec k v) (c + v * bv true))) = G F (i + 1) k c :=
  Found.Pnp2756.sv_ext _ _ (fun v => by
    show gd k v (G F i (dec k v) (c + v * 1)) = gd k v (G F i (dec k v) (c + v))
    rw [Nat.mul_one])

/-- **The weighted class count is a binomial convolution.** -/
theorem skv_conv (x : Nat -> Bool) (F : Nat -> Nat) : forall (n : Nat) (k : Nat -> Nat) (c : Nat),
    SKV x F n k c = conv (fun i => C (wt x n) i * G F i k c) (C (zr x n)) (tot k)
  | 0, k, c => by
    show cond (Nat.beq (tot k) 0) (F c) 0 = conv (fun i => C 0 i * G F i k c) (C 0) (tot k)
    cases ht : tot k with
    | zero =>
      show F c = C 0 0 * SKV (fun _ => false) F (tot k) k c * C 0 0
      show F c = 1 * SKV (fun _ => false) F (tot k) k c * 1
      rw [Nat.one_mul, Nat.mul_one, ht]
      show F c = cond (Nat.beq (tot k) 0) (F c) 0
      rw [ht]
      rfl
    | succ m =>
      show 0 = C 0 0 * G F 0 k c * C 0 (m + 1) + conv (fun i => C 0 (i + 1) * G F (i + 1) k c) (C 0) m
      rw [LibVandermonde.conv_zero_left (C 0) m _ (fun i => by show 0 * G F (i + 1) k c = 0; exact Nat.zero_mul _)]
      rfl
  | n + 1, k, c => by
    show SKV x F n k c + sv (fun v => gd k v (SKV x F n (dec k v) (c + v * bv (x n)))) = _
    cases ht : tot k with
    | zero =>
      have hs : sv (fun v => gd k v (SKV x F n (dec k v) (c + v * bv (x n)))) = 0 :=
        (Found.Pnp2756.sv_gd_ext k _ (fun _ => 0) (fun v _ ht2 => nomatch (ht2.trans ht))).trans (Found.Pnp2756.sv_gd0 k)
      rw [skv_conv x F n k c, ht, hs]
      show C (wt x n) 0 * G F 0 k c * C (zr x n) 0 + 0 = C (wt x (n + 1)) 0 * G F 0 k c * C (zr x (n + 1)) 0
      rw [LibBinom.C_zero_right, LibBinom.C_zero_right, LibBinom.C_zero_right (wt x (n + 1)), LibBinom.C_zero_right (zr x (n + 1))]
      rfl
    | succ K =>
      have hs : sv (fun v => gd k v (SKV x F n (dec k v) (c + v * bv (x n)))) =
          sv (fun v => gd k v (conv (fun i => C (wt x n) i * G F i (dec k v) (c + v * bv (x n))) (C (zr x n)) K)) :=
        Found.Pnp2756.sv_gd_ext k _ _ (fun v _ ht2 => by
          rw [skv_conv x F n (dec k v), Nat.succ.inj (ht2.trans ht)])
      rw [skv_conv x F n k c, ht, hs, conv_svgd k (wt x n) (fun v i => G F i (dec k v) (c + v * bv (x n))) (C (zr x n)) K]
      cases hx : x n with
      | false =>
        have hw : wt x (n + 1) = wt x n := by show wt x n + bv (x n) = _; rw [hx]; rfl
        have hz : zr x (n + 1) = zr x n + 1 := by show zr x n + bv (!(x n)) = _; rw [hx]; rfl
        rw [hw, hz, Found.Pnp2749.conv_pascal]
        have he : conv (fun i => C (wt x n) i * sv (fun v => gd k v (G F i (dec k v) (c + v * bv false)))) (C (zr x n)) K =
            conv (fun i => C (wt x n) i * G F i k c) (C (zr x n)) K :=
          conv_extB (C (zr x n)) K _ _ (fun i hi => by
            show C (wt x n) i * sv (fun v => gd k v (G F i (dec k v) c)) = C (wt x n) i * G F i k c
            rw [Found.Pnp2756.g_false F i k c (by rw [ht]; exact Nat.lt_succ_of_le hi)])
        rw [he]
      | true =>
        have hw : wt x (n + 1) = wt x n + 1 := by show wt x n + bv (x n) = _; rw [hx]; rfl
        have hz : zr x (n + 1) = zr x n := by show zr x n + bv (!(x n)) = _; rw [hx]; rfl
        rw [hw, hz]
        have hpt : forall i, C (wt x n + 1) i * G F i k c =
            C (wt x n) i * G F i k c + shift (fun i => C (wt x n) i * G F (i + 1) k c) i := by
          intro i
          cases i with
          | zero => show C (wt x n + 1) 0 * G F 0 k c = C (wt x n) 0 * G F 0 k c + 0; rw [LibBinom.C_zero_right, LibBinom.C_zero_right]; rfl
          | succ i =>
            show C (wt x n + 1) (i + 1) * G F (i + 1) k c = C (wt x n) (i + 1) * G F (i + 1) k c + C (wt x n) i * G F (i + 1) k c
            rw [LibBinom.pascal]
            generalize C (wt x n) i = A
            generalize C (wt x n) (i + 1) = B
            generalize G F (i + 1) k c = D
            lib_nat
        rw [LibVandermonde.conv_ext (C (zr x n)) (K + 1) _ _ hpt, LibVandermonde.conv_add, LibVandermonde.conv_shift]
        have he : conv (fun i => C (wt x n) i * sv (fun v => gd k v (G F i (dec k v) (c + v * bv true)))) (C (zr x n)) K =
            conv (fun i => C (wt x n) i * G F (i + 1) k c) (C (zr x n)) K :=
          LibVandermonde.conv_ext (C (zr x n)) K _ _ (fun i => by rw [cv1 k F i c])
        rw [he]

/-- The class list of the count form Tc for weighted classes (k, F) with offset 0. -/
def toTc (F0 : Nat -> Nat) : List (Prod (Nat -> Nat) (Nat -> Nat)) -> List (Prod Nat (Nat -> Nat))
  | [] => []
  | p :: cls => (tot p.1, fun j => G p.2 j p.1 0) :: toTc F0 cls

/-- The number of true gates of a weighted symmetric depth-2 circuit. -/
def cntW (x : Nat -> Bool) (n : Nat) : List (Prod (Nat -> Nat) (Nat -> Nat)) -> Nat
  | [] => 0
  | p :: cls => SKV x p.2 n p.1 0 + cntW x n cls

theorem cntW_Tc (x : Nat -> Bool) (n : Nat) (F0 : Nat -> Nat) : forall cls, cntW x n cls = Tc (toTc F0 cls) (wt x n) (zr x n)
  | [] => rfl
  | p :: cls => by
    show SKV x p.2 n p.1 0 + cntW x n cls = conv (fun i => C (wt x n) i * G p.2 (0 + i) p.1 0) (C (zr x n)) (tot p.1) + Tc (toTc F0 cls) (wt x n) (zr x n)
    rw [skv_conv x p.2 n p.1 0, cntW_Tc x n F0 cls,
      LibVandermonde.conv_ext (C (zr x n)) (tot p.1) (fun i => C (wt x n) i * G p.2 (0 + i) p.1 0) (fun i => C (wt x n) i * G p.2 i p.1 0)
        (fun i => by rw [Nat.zero_add])]

theorem toTc_bound (F0 : Nat -> Nat) (B : Nat) : forall (cls : List (Prod (Nat -> Nat) (Nat -> Nat))),
    (forall p, List.Mem p cls -> tot p.1 < B) -> forall q, List.Mem q (toTc F0 cls) -> q.1 < B
  | [], _, _, hq => nomatch hq
  | p :: cls, h, q, hq => by
    cases hq with
    | head => exact h p (.head _)
    | tail _ h' => exact toTc_bound F0 B cls (fun p' hp => h p' (.tail _ hp)) q h'

/-- **Symmetric depth-2 MOD_6 circuits with any weights and small fan-in do not compute AND.** -/
theorem sym_andW (r c0 e f : Nat) (cls : List (Prod (Nat -> Nat) (Nat -> Nat)))
    (hk2 : forall p, List.Mem p cls -> tot p.1 < 2 ^ e) (hk3 : forall p, List.Mem p cls -> tot p.1 < 3 ^ f)
    (h : forall x : Nat -> Bool, Nat.beq (md 6 (c0 + cntW x (2 ^ e * 3 ^ f + r) cls)) 0 = Nat.beq (zr x (2 ^ e * 3 ^ f + r)) 0) :
    False := by
  have h1 := h (fun _ => true)
  have h2 := h (Found.Pnp2752.xD (2 ^ e * 3 ^ f))
  rw [cntW_Tc _ _ (fun _ => 0), Found.Pnp2752.wt_true, Found.Pnp2752.zr_true] at h1
  rw [cntW_Tc _ _ (fun _ => 0), (Found.Pnp2752.wt_xD _ r).1, (Found.Pnp2752.wt_xD _ r).2] at h2
  have hb2 := toTc_bound (fun _ => 0) (2 ^ e) cls hk2
  have hb3 := toTc_bound (fun _ => 0) (3 ^ f) cls hk3
  have hm2 : md 2 (Tc (toTc (fun _ => 0) cls) (2 ^ e * 3 ^ f + r) 0) = md 2 (Tc (toTc (fun _ => 0) cls) r (2 ^ e * 3 ^ f)) := by
    have := Found.Pnp2752.Tc_iter2 e _ hb2 (3 ^ f) r 0
    rw [Nat.add_comm r, Nat.zero_add] at this
    exact this
  have hm3 : md 3 (Tc (toTc (fun _ => 0) cls) (2 ^ e * 3 ^ f + r) 0) = md 3 (Tc (toTc (fun _ => 0) cls) r (2 ^ e * 3 ^ f)) := by
    have := Found.Pnp2752.Tc_iter3 f _ hb3 (2 ^ e) r 0
    rw [Nat.add_comm r, Nat.zero_add, Nat.mul_comm (3 ^ f)] at this
    exact this
  have h6 := Found.Pnp2698.md6_eq _ _ (md_addc 2 p2 c0 _ c0 _ rfl hm2) (md_addc 3 p3 c0 _ c0 _ rfl hm3)
  rw [h6, h2] at h1
  have hD : 0 < 2 ^ e * 3 ^ f := Nat.mul_pos (Found.Pnp2752.pos_pow 2 p2 e) (Found.Pnp2752.pos_pow 3 p3 f)
  obtain ⟨D, hDe⟩ : Exists fun D => 2 ^ e * 3 ^ f = D + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hD).symm⟩
  rw [hDe] at h1
  exact Bool.noConfusion h1

/-- The first weighted class with fan-in at least A or at least B. -/
def bigW (A B : Nat) : List (Prod (Nat -> Nat) (Nat -> Nat)) -> Option (Prod (Nat -> Nat) (Nat -> Nat))
  | [] => none
  | q :: cls => cond (Nat.ble A (tot q.1) || Nat.ble B (tot q.1)) (some q) (bigW A B cls)

theorem bigW_none (A B : Nat) : forall cls : List (Prod (Nat -> Nat) (Nat -> Nat)), bigW A B cls = none ->
    forall q, List.Mem q cls -> tot q.1 < A /\ tot q.1 < B
  | [], _, _, h => nomatch h
  | q :: cls, h, q', hq => by
    cases e1 : Nat.ble A (tot q.1) with
    | true =>
      have : bigW A B (q :: cls) = some q := by show cond (Nat.ble A (tot q.1) || Nat.ble B (tot q.1)) _ _ = _; rw [e1]; rfl
      rw [this] at h; cases h
    | false =>
      cases e2 : Nat.ble B (tot q.1) with
      | true =>
        have : bigW A B (q :: cls) = some q := by show cond (Nat.ble A (tot q.1) || Nat.ble B (tot q.1)) _ _ = _; rw [e1, e2]; rfl
        rw [this] at h; cases h
      | false =>
        have hrest : bigW A B cls = none := by
          have : bigW A B (q :: cls) = bigW A B cls := by show cond (Nat.ble A (tot q.1) || Nat.ble B (tot q.1)) _ _ = _; rw [e1, e2]; rfl
          rw [<- this]; exact h
        cases hq with
        | head => exact ⟨Found.Pnp2754.lt_of_ble_false _ _ e1, Found.Pnp2754.lt_of_ble_false _ _ e2⟩
        | tail _ h' => exact bigW_none A B cls hrest q' h'

theorem bigW_some (A B : Nat) : forall (cls : List (Prod (Nat -> Nat) (Nat -> Nat))) (q : Prod (Nat -> Nat) (Nat -> Nat)),
    bigW A B cls = some q -> List.Mem q cls /\ (A ≤ tot q.1 \/ B ≤ tot q.1)
  | [], _, h => nomatch h
  | q0 :: cls, q, h => by
    cases e1 : Nat.ble A (tot q0.1) with
    | true =>
      have : bigW A B (q0 :: cls) = some q0 := by show cond (Nat.ble A (tot q0.1) || Nat.ble B (tot q0.1)) _ _ = _; rw [e1]; rfl
      rw [this] at h; cases h; exact ⟨.head _, Or.inl (Nat.le_of_ble_eq_true e1)⟩
    | false =>
      cases e2 : Nat.ble B (tot q0.1) with
      | true =>
        have : bigW A B (q0 :: cls) = some q0 := by show cond (Nat.ble A (tot q0.1) || Nat.ble B (tot q0.1)) _ _ = _; rw [e1, e2]; rfl
        rw [this] at h; cases h; exact ⟨.head _, Or.inr (Nat.le_of_ble_eq_true e2)⟩
      | false =>
        have : bigW A B (q0 :: cls) = bigW A B cls := by show cond (Nat.ble A (tot q0.1) || Nat.ble B (tot q0.1)) _ _ = _; rw [e1, e2]; rfl
        rw [this] at h
        obtain ⟨hm, hq⟩ := bigW_some A B cls q h
        exact ⟨.tail _ hm, hq⟩

/-- **A weighted symmetric AND circuit has a class of large fan-in.** -/
theorem sym_faninW (r c0 e f : Nat) (cls : List (Prod (Nat -> Nat) (Nat -> Nat)))
    (h : forall x : Nat -> Bool, Nat.beq (md 6 (c0 + cntW x (2 ^ e * 3 ^ f + r) cls)) 0 = Nat.beq (zr x (2 ^ e * 3 ^ f + r)) 0) :
    Exists fun q => List.Mem q cls /\ (2 ^ e ≤ tot q.1 \/ 3 ^ f ≤ tot q.1) := by
  cases hb : bigW (2 ^ e) (3 ^ f) cls with
  | none =>
    have hs := bigW_none _ _ cls hb
    exact (sym_andW r c0 e f cls (fun q hq => (hs q hq).1) (fun q hq => (hs q hq).2) h).elim
  | some q => exact ⟨q, bigW_some _ _ cls q hb⟩

end Found.Pnp2757

#print axioms Found.Pnp2757.conv_extB
#print axioms Found.Pnp2757.conv_gd
#print axioms Found.Pnp2757.conv_sv
#print axioms Found.Pnp2757.conv_svgd
#print axioms Found.Pnp2757.cv1
#print axioms Found.Pnp2757.skv_conv
#print axioms Found.Pnp2757.cntW_Tc
#print axioms Found.Pnp2757.toTc_bound
#print axioms Found.Pnp2757.sym_andW
#print axioms Found.Pnp2757.bigW_none
#print axioms Found.Pnp2757.bigW_some
#print axioms Found.Pnp2757.sym_faninW
