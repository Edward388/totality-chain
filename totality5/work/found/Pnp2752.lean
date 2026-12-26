/-
  T330 piece 2752. found/Pnp2752 -- W53s attack (a') symmetric depth 2, steps S4b and S5: symmetric depth-2 MOD_6
  circuits with 0/1 weights need large fan-in for AND. A symmetric circuit whose bottom gates have 0/1 weights is a
  list of full orbits: a class (k, F) is the gates F(number of true inputs in K) for all k-subsets K of the n inputs.
  Its number of true gates cntS x n cls depends only on the numbers w, z of true and false inputs (cnt_Tc, via
  Pnp2749.sk_conv). If every class has k < 2^e and k < 3^f, this count is periodic mod 2 under moving 2^e inputs
  from true to false and mod 3 under moving 3^f (Tc_iter2, Tc_iter3, from Pnp2751). Moving D = 2^e 3^f inputs
  changes neither, so the top MOD_6 gate [c0 + count = 0 mod 6] cannot separate the all-true input from one with D
  false inputs: no such circuit computes AND_n (sym_and) once 2^e 3^f <= n. So some class has fan-in k >= 2^e or
  k >= 3^f; with 2^e, 3^f the least powers above the largest fan-in K this gives 6 (K + 1)^2 > n, and that class alone
  has C(n, K) gates (derived here; the general-weight case is Pago, arXiv:2604.04760, Thm 3.1, original checked).
    * Tc, cntS, cnt_Tc, md_addc, Tc_per2, Tc_per3, Tc_iter2, Tc_iter3, wt_true, zr_true, xD, wt_xD, zr_xD, sym_and.
  CIC dependence: none.
-/
import found.Pnp2751
import found.Pnp2698
namespace Found.Pnp2752
set_option autoImplicit false
open LibBinom (C)
open LibVandermonde (conv)
open LibMod (md)
open Found.Pnp2749 (bv SK wt zr)
open Found.Pnp2751 (p2 p3)

/-- The count of a class list as a function of the numbers of true and false inputs. -/
def Tc : List (Prod Nat (Nat -> Nat)) -> Nat -> Nat -> Nat
  | [], _, _ => 0
  | p :: cls, w, z => conv (fun i => C w i * p.2 (0 + i)) (C z) p.1 + Tc cls w z

/-- The number of true gates of a symmetric circuit given by classes (k, F). -/
def cntS (x : Nat -> Bool) (n : Nat) : List (Prod Nat (Nat -> Nat)) -> Nat
  | [] => 0
  | p :: cls => SK x p.2 n p.1 0 + cntS x n cls

theorem cnt_Tc (x : Nat -> Bool) (n : Nat) : forall cls, cntS x n cls = Tc cls (wt x n) (zr x n)
  | [] => rfl
  | p :: cls => by
    show SK x p.2 n p.1 0 + cntS x n cls = _
    rw [Found.Pnp2749.sk_conv, cnt_Tc x n cls]
    rfl

theorem md_addc (p : Nat) (hp : 0 < p) (a b a' b' : Nat) (h1 : md p a = md p a') (h2 : md p b = md p b') :
    md p (a + b) = md p (a' + b') := by
  rw [LibMod.md_add hp, h1, h2, <- LibMod.md_add hp]

theorem Tc_per2 (e : Nat) : forall (cls : List (Prod Nat (Nat -> Nat))), (forall q, List.Mem q cls -> q.1 < 2 ^ e) ->
    forall w z, md 2 (Tc cls (w + 2 ^ e) z) = md 2 (Tc cls w (z + 2 ^ e))
  | [], _, _, _ => rfl
  | q :: cls, hk, w, z => by
    show md 2 (conv _ (C z) q.1 + Tc cls (w + 2 ^ e) z) = md 2 (conv _ (C (z + 2 ^ e)) q.1 + Tc cls w (z + 2 ^ e))
    apply md_addc 2 p2
    · apply Found.Pnp2751.conv_md 2 p2
      · intro i hi
        exact Found.Pnp2751.mul_md 2 p2 _ _ _ (Found.Pnp2751.C_per2 e w i (Nat.lt_of_le_of_lt hi (hk q (.head _))))
      · intro i hi
        exact (Found.Pnp2751.C_per2 e z i (Nat.lt_of_le_of_lt hi (hk q (.head _)))).symm
    · exact Tc_per2 e cls (fun q' h => hk q' (.tail _ h)) w z

theorem Tc_per3 (f : Nat) : forall (cls : List (Prod Nat (Nat -> Nat))), (forall q, List.Mem q cls -> q.1 < 3 ^ f) ->
    forall w z, md 3 (Tc cls (w + 3 ^ f) z) = md 3 (Tc cls w (z + 3 ^ f))
  | [], _, _, _ => rfl
  | q :: cls, hk, w, z => by
    show md 3 (conv _ (C z) q.1 + Tc cls (w + 3 ^ f) z) = md 3 (conv _ (C (z + 3 ^ f)) q.1 + Tc cls w (z + 3 ^ f))
    apply md_addc 3 p3
    · apply Found.Pnp2751.conv_md 3 p3
      · intro i hi
        exact Found.Pnp2751.mul_md 3 p3 _ _ _ (Found.Pnp2751.C_per3 f w i (Nat.lt_of_le_of_lt hi (hk q (.head _))))
      · intro i hi
        exact (Found.Pnp2751.C_per3 f z i (Nat.lt_of_le_of_lt hi (hk q (.head _)))).symm
    · exact Tc_per3 f cls (fun q' h => hk q' (.tail _ h)) w z

theorem ea (w P q : Nat) : w + P * (q + 1) = (w + P * q) + P := by lib_nat
theorem eb (z P q : Nat) : z + P + P * q = z + P * (q + 1) := by lib_nat

theorem Tc_iter2 (e : Nat) (cls : List (Prod Nat (Nat -> Nat))) (hk : forall q, List.Mem q cls -> q.1 < 2 ^ e) :
    forall (q w z : Nat), md 2 (Tc cls (w + 2 ^ e * q) z) = md 2 (Tc cls w (z + 2 ^ e * q))
  | 0, w, z => rfl
  | q + 1, w, z => by
    rw [ea, Tc_per2 e cls hk, Tc_iter2 e cls hk q w (z + 2 ^ e), eb]

theorem Tc_iter3 (f : Nat) (cls : List (Prod Nat (Nat -> Nat))) (hk : forall q, List.Mem q cls -> q.1 < 3 ^ f) :
    forall (q w z : Nat), md 3 (Tc cls (w + 3 ^ f * q) z) = md 3 (Tc cls w (z + 3 ^ f * q))
  | 0, w, z => rfl
  | q + 1, w, z => by
    rw [ea, Tc_per3 f cls hk, Tc_iter3 f cls hk q w (z + 3 ^ f), eb]

theorem wt_true : forall n, wt (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by show wt (fun _ => true) n + 1 = n + 1; rw [wt_true n]

theorem zr_true : forall n, zr (fun _ => true) n = 0
  | 0 => rfl
  | n + 1 => by show zr (fun _ => true) n + 0 = 0; rw [zr_true n]

/-- The input with the first D inputs false and the rest true. -/
def xD (D : Nat) (i : Nat) : Bool := Nat.ble D i

theorem wt_low (D : Nat) : forall m, m ≤ D -> wt (xD D) m = 0 /\ zr (xD D) m = m
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, h => by
    have ih := wt_low D m (Nat.le_of_succ_le h)
    have hb : xD D m = false := by
      unfold xD
      cases e : Nat.ble D m with
      | false => rfl
      | true => exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_trans h (Nat.le_of_ble_eq_true e))) (Nat.lt_irrefl m)
    refine ⟨?_, ?_⟩
    · show wt (xD D) m + bv (xD D m) = 0; rw [ih.1, hb]; rfl
    · show zr (xD D) m + bv (!(xD D m)) = m + 1; rw [ih.2, hb]; rfl

theorem wt_xD (D : Nat) : forall r, wt (xD D) (D + r) = r /\ zr (xD D) (D + r) = D
  | 0 => wt_low D D (Nat.le_refl D)
  | r + 1 => by
    have ih := wt_xD D r
    have hb : xD D (D + r) = true := Nat.ble_eq_true_of_le (Nat.le_add_right D r)
    refine ⟨?_, ?_⟩
    · show wt (xD D) (D + r) + bv (xD D (D + r)) = r + 1; rw [ih.1, hb]; rfl
    · show zr (xD D) (D + r) + bv (!(xD D (D + r))) = D; rw [ih.2, hb]; rfl

theorem pos_pow (b : Nat) (hb : 0 < b) : forall k : Nat, 0 < b ^ k
  | 0 => Nat.succ_pos 0
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pos_pow b hb k) hb

/-- **Symmetric depth-2 MOD_6 circuits with 0/1 weights and small fan-in do not compute AND.**
  The top gate accepts exactly when c0 + count is 0 mod 6; AND_n is written as "no input is false". -/
theorem sym_and (r c0 e f : Nat) (cls : List (Prod Nat (Nat -> Nat)))
    (hk2 : forall q, List.Mem q cls -> q.1 < 2 ^ e) (hk3 : forall q, List.Mem q cls -> q.1 < 3 ^ f)
    (h : forall x : Nat -> Bool, Nat.beq (md 6 (c0 + cntS x (2 ^ e * 3 ^ f + r) cls)) 0 = Nat.beq (zr x (2 ^ e * 3 ^ f + r)) 0) :
    False := by
  have h1 := h (fun _ => true)
  have h2 := h (xD (2 ^ e * 3 ^ f))
  rw [cnt_Tc, wt_true, zr_true] at h1
  rw [cnt_Tc, (wt_xD _ r).1, (wt_xD _ r).2] at h2
  have hm2 : md 2 (Tc cls (2 ^ e * 3 ^ f + r) 0) = md 2 (Tc cls r (2 ^ e * 3 ^ f)) := by
    have := Tc_iter2 e cls hk2 (3 ^ f) r 0
    rw [Nat.add_comm r, Nat.zero_add] at this
    exact this
  have hm3 : md 3 (Tc cls (2 ^ e * 3 ^ f + r) 0) = md 3 (Tc cls r (2 ^ e * 3 ^ f)) := by
    have := Tc_iter3 f cls hk3 (2 ^ e) r 0
    rw [Nat.add_comm r, Nat.zero_add, Nat.mul_comm (3 ^ f)] at this
    exact this
  have h6 : md 6 (c0 + Tc cls (2 ^ e * 3 ^ f + r) 0) = md 6 (c0 + Tc cls r (2 ^ e * 3 ^ f)) :=
    Found.Pnp2698.md6_eq _ _ (md_addc 2 p2 _ _ _ _ rfl hm2) (md_addc 3 p3 _ _ _ _ rfl hm3)
  rw [h6, h2] at h1
  have hD : 0 < 2 ^ e * 3 ^ f := Nat.mul_pos (pos_pow 2 p2 e) (pos_pow 3 p3 f)
  obtain ⟨D, hDe⟩ : Exists fun D => 2 ^ e * 3 ^ f = D + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hD).symm⟩
  rw [hDe] at h1
  exact Bool.noConfusion h1

end Found.Pnp2752

#print axioms Found.Pnp2752.cnt_Tc
#print axioms Found.Pnp2752.md_addc
#print axioms Found.Pnp2752.Tc_per2
#print axioms Found.Pnp2752.Tc_per3
#print axioms Found.Pnp2752.ea
#print axioms Found.Pnp2752.eb
#print axioms Found.Pnp2752.Tc_iter2
#print axioms Found.Pnp2752.Tc_iter3
#print axioms Found.Pnp2752.wt_true
#print axioms Found.Pnp2752.zr_true
#print axioms Found.Pnp2752.wt_low
#print axioms Found.Pnp2752.wt_xD
#print axioms Found.Pnp2752.pos_pow
#print axioms Found.Pnp2752.sym_and
