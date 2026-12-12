/-
  T330 piece 546. found/Pnp546 -- the regions of one mask, over all restrictions with l stars
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  With Pnp545.region_countG and Pnp374.cr_ratio, for regions with paths of length s and masks in Mk
      #regions * d^s <= |Mk| * cR n l * (16 w l)^s                              (region_ratioG).
  A region whose mask marks j DNFs has a path of length at least (k+1) j (Pnp449.reg_trues). So if
  4 * 16 w l <= d, the regions of one mask mk number at most 2 cR n l / 2^((k+1) trues mk)
      #regions(mk) * 2^((k+1) trues mk) <= 2 cR (l+d) l                          (mask_total).
  The number of DNFs does not enter.
    * region_ratioG, len_nil, g1, ratio_quarter, f5, sumTo_mul, pow2_le, mask_total.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp545
import lib.Semi

namespace Found.Pnp546

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp368 (NodupB)
open Found.Pnp369 (VK cR)
open Found.Pnp373 (filtB mem_filtB nodup_filtB)
open Found.Pnp374 (cr_ratio mul_pow')
open Found.Pnp440 (a1 a2)
open Found.Pnp442 (trues pow_mono' one_le_pow)
open Found.Pnp446 (regs)
open Found.Pnp449 (eqTR reg_trues)
open Found.Pnp453 (sumTo ratio_half geom_total)
open Found.Pnp454 (len_le_split path_le)
open Found.Pnp545 (region_countG)

theorem region_ratioG (Ds : List DNF) (k0 s d w k : Nat) (Mk : List (List Bool))
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < k0 + s + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hL : NodupB eqTR L)
    (hb : forall x, x ∈ L -> x.1.1 ∈ VK (k0 + s + d) (k0 + s) /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1) /\
      x.1.2.length = s) (hMk : forall x, x ∈ L -> x.2 ∈ Mk) :
    L.length * d ^ s <= Mk.length * (cR (k0 + s + d) (k0 + s) * (16 * w * (k0 + s)) ^ s) := by
  have hc := region_countG Ds (k0 + s + d) k0 s w k Mk hcs hn hw L hL hb hMk
  have hr := cr_ratio (k0 + s + d) d s k0 (Nat.le_refl _)
  have h1 := Nat.mul_le_mul_right (d ^ s) hc
  rw [a1 Mk.length (cR (k0 + s + d) k0) ((w * 4 * 2) ^ s) (d ^ s)] at h1
  have h2 := Nat.mul_le_mul_left Mk.length (Nat.mul_le_mul_left ((w * 4 * 2) ^ s) hr)
  rw [a2 Mk.length ((w * 4 * 2) ^ s) ((2 * (k0 + s)) ^ s) (cR (k0 + s + d) (k0 + s))] at h2
  have e8 : 16 * w * (k0 + s) = (w * 4 * 2) * (2 * (k0 + s)) := by lib_nat
  rw [e8, mul_pow']
  exact Nat.le_trans h1 h2

theorem len_nil {α : Type} : forall L : List α, (forall x, x ∈ L -> False) -> L.length = 0
  | [], _ => rfl
  | x :: _, h => absurd (List.Mem.head _) (fun hx => h x hx)

theorem g1 (X T M A : Nat) (h : X * T <= M * A) (S : Nat) : X * S * T <= M * (S * A) := by
  have e1 : X * S * T = S * (X * T) := by lib_nat
  have e2 : M * (S * A) = S * (M * A) := by lib_nat
  rw [e1, e2]
  exact Nat.mul_le_mul_left S h

theorem tw (A : Nat) : A + A = 2 * A := by lib_nat

/-- With 4 A <= d, ratio form gives X * 2^s * 2^s <= M. -/
theorem ratio_quarter (X M A d s : Nat) (hA : 1 <= A) (h4 : 2 * (2 * A) <= d) (h : X * d ^ s <= M * A ^ s) :
    X * 2 ^ s * 2 ^ s <= M := by
  have h' : X * 2 ^ s * d ^ s <= M * (2 * A) ^ s := by
    rw [mul_pow']
    exact g1 _ _ _ _ h _
  exact ratio_half (X * 2 ^ s) M (2 * A) d s (Nat.le_trans hA (Nat.le_trans (Nat.le_add_left A A) (Nat.le_of_eq (tw A)))) h4 h'

theorem f5 (C : Nat) : 1 * C = C := Nat.one_mul C

theorem sumTo_mul (N : Nat -> Nat) (c : Nat) : forall l : Nat, sumTo N l * c = sumTo (fun s => N s * c) l
  | 0 => rfl
  | l + 1 => by
    show (sumTo N l + N (l + 1)) * c = sumTo (fun s => N s * c) l + N (l + 1) * c
    rw [Found.Owf3.add_mul' (sumTo N l) (N (l + 1)) c, sumTo_mul N c l]

theorem pow2_le (a s : Nat) (h : a <= s) : 2 ^ a <= 2 ^ s := by
  obtain ⟨j, e⟩ := Found.Pnp544.le_dest h
  rw [<- e, Found.Pnp544.pow_addM 2 a j]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (one_le_pow 2 (Nat.le_succ 1) j))

/-- The regions of one mask. -/
theorem mask_total (Ds : List DNF) (k l d w : Nat) (mk : List Bool)
    (hA : 1 <= 16 * w * l) (h4 : 2 * (2 * (16 * w * l)) <= d)
    (hcs : forall D, D ∈ Ds -> forall tm, tm ∈ D -> Cst tm)
    (hn : forall D, D ∈ Ds -> forall tm : Term, tm ∈ D -> forall u, u ∈ vs tm -> u < l + d)
    (hw : forall D, D ∈ Ds -> forall tm, tm ∈ D -> tm.length <= w)
    (L : List ((List (Option Bool) × List (Nat × Bool)) × List Bool)) (hnd : NodupB eqTR L)
    (hmem : forall x, x ∈ L -> x.1.1 ∈ VK (l + d) l /\ (x.1.2, x.2) ∈ regs k Ds (get x.1.1))
    (hmk : forall x, x ∈ L -> x.2 = mk) :
    L.length * 2 ^ ((k + 1) * trues mk) <= 2 * cR (l + d) l := by
  have hle : forall x, x ∈ L -> x.1.2.length <= l := fun x hx => by
    have hm := hmem x hx
    exact path_le Ds k (l + d) l hcs hn x.1.1 hm.1 (x.1.2, x.2) hm.2
  rw [len_le_split (fun x => x.1.2.length) l _ hle, sumTo_mul]
  refine geom_total _ _ l (fun s hs => ?_)
  obtain ⟨k0, hk0⟩ := Nat.le.dest hs
  have e1 : l + d = k0 + s + d := by rw [<- hk0, Nat.add_comm s k0]
  have e2 : l = k0 + s := by rw [<- hk0, Nat.add_comm s k0]
  show (filtB (fun x => Nat.beq x.1.2.length s) L).length * 2 ^ ((k + 1) * trues mk) * 2 ^ s <= cR (l + d) l
  cases Nat.lt_or_ge s ((k + 1) * trues mk) with
  | inl hlt =>
    have h0 : (filtB (fun x => Nat.beq x.1.2.length s) L).length = 0 := len_nil _ (fun x hx => by
      have hm := mem_filtB _ _ x hx
      have hr : (k + 1) * trues x.2 <= x.1.2.length := reg_trues k Ds _ _ (hmem x hm.1).2
      have hs' : x.1.2.length = s := Found.Pnp329.beq_eq _ _ hm.2
      rw [hmk x hm.1, hs'] at hr
      exact absurd hr (Nat.not_le_of_gt hlt))
    rw [h0, Nat.zero_mul, Nat.zero_mul]
    exact Nat.zero_le _
  | inr hge =>
    have hr := region_ratioG Ds k0 s d w k [mk] hcs (by rw [<- e1]; exact hn) hw
      (filtB (fun x => Nat.beq x.1.2.length s) L)
      (nodup_filtB _ _ _ hnd) (fun x hx => by
        have hm := mem_filtB _ _ x hx
        have hm2 := hmem x hm.1
        refine ⟨?_, hm2.2, Found.Pnp329.beq_eq _ _ hm.2⟩
        have h0 := hm2.1
        rw [e1, e2] at h0
        exact h0)
      (fun x hx => by rw [hmk x (mem_filtB _ _ x hx).1]; exact List.Mem.head _)
    rw [<- e2] at hr
    have hr' : (filtB (fun x => Nat.beq x.1.2.length s) L).length * d ^ s <=
        cR (l + d) l * (16 * w * l) ^ s := by
      refine Nat.le_trans hr (Nat.le_of_eq ?_)
      show 1 * (cR (l + d) l * (16 * w * l) ^ s) = _
      exact f5 _
    have hq := ratio_quarter _ _ _ d s hA h4 hr'
    exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ s)
      (Nat.mul_le_mul_left _ (pow2_le _ s hge))) hq

end Found.Pnp546

#print axioms Found.Pnp546.region_ratioG
#print axioms Found.Pnp546.len_nil
#print axioms Found.Pnp546.g1
#print axioms Found.Pnp546.tw
#print axioms Found.Pnp546.ratio_quarter
#print axioms Found.Pnp546.f5
#print axioms Found.Pnp546.sumTo_mul
#print axioms Found.Pnp546.pow2_le
#print axioms Found.Pnp546.mask_total
