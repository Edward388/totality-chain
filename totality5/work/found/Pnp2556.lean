/-
  T330 piece 2556. found/Pnp2556 -- W37 attack (pp) / W52: any function of t MOD_6 linear forms computing AND_n.
  If the input enters a circuit only through t linear forms sum_j a_i(j) x_j mod 6 (any weights), and the output is
  any function F of the vector of these t values, then computing AND_n forces n < (2t + 3^k)(t + 1) for every k with
  t < 2 3^k (and_lowerF). This covers depth-2 MOD_6 with any top (Pnp2554) and depth-3 MOD_6 o ANY o MOD_6 circuits
  whose middle gates share bottom gates (wall W52): t counts the bottom MOD_6 gates. Proof: on the first
  n' = (2t + 3^k)(t + 1) inputs use window 4's map XK (Gs = the weight list, G = 1), the rest fixed to true. Every
  form then takes the same value as on the all-ones input (kj_big), so F is constant, while AND is NOR of one bit.
    * gsW, MW, mw_cons, mw_all, val_ext, vec_const, and_lowerF.
  CIC dependence: none.
-/
import found.Pnp2554
namespace Found.Pnp2556
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccKillT (BG Lk)
open LibAccKillJunta (XK)
open LibAccGenWin (gA)
open LibAccLucasT (pw3)
open Found.Pnp2468 (andB)
open Found.Pnp2554 (sw_wcong sw_xcong sw_split ext ext_lo ext_hi and_split lt_or_add len_map')

def gsW (as : List (Nat -> Nat)) : List BG := as.map (fun a => (0, (a, fun _ => 0)))

def MW (G : List BG) : Nat -> List (Nat -> Nat) -> Prop
  | _, [] => True
  | j, a :: as => (j < G.length /\ forall m, gA G j m = a m) /\ MW G (j + 1) as

theorem mw_cons (h : BG) (G : List BG) : forall (as : List (Nat -> Nat)) (j : Nat), MW G j as -> MW (h :: G) (j + 1) as
  | [], _, _ => trivial
  | _ :: as, j, hm => ⟨⟨Nat.succ_lt_succ hm.1.1, hm.1.2⟩, mw_cons h G as (j + 1) hm.2⟩

theorem mw_all : forall as : List (Nat -> Nat), MW (gsW as) 0 as
  | [] => trivial
  | _ :: as => ⟨⟨Nat.zero_lt_succ _, fun _ => rfl⟩, mw_cons _ _ as 0 (mw_all as)⟩

/-- A form on the padded input: its value with the first N inputs given by y, the rest true. -/
theorem val_ext (a : Nat -> Nat) (N r : Nat) (y : Nat -> Bool) :
    md 6 (sw a (ext N y) (N + r)) = md 6 (md 6 (sw a y N) + sw (fun i => a (N + i)) (fun _ => true) r) := by
  rw [sw_split, sw_xcong a (ext N y) y N (fun k hk => ext_lo N y k hk),
    sw_xcong (fun i => a (N + i)) (fun i => ext N y (N + i)) (fun _ => true) r (fun k _ => ext_hi N y k),
    LibMod.md_add_l (Nat.zero_lt_succ 5)]

theorem vec_const (G : List BG) (k r : Nat) (u : Nat -> Bool) : forall (as : List (Nat -> Nat)) (j : Nat), MW G j as ->
    as.map (fun a => md 6 (sw a (ext (Lk G k * ((G.length + 1) * 1)) (XK G k u)) (Lk G k * ((G.length + 1) * 1) + r))) =
    as.map (fun a => md 6 (sw a (ext (Lk G k * ((G.length + 1) * 1)) (fun _ => true)) (Lk G k * ((G.length + 1) * 1) + r)))
  | [], _, _ => rfl
  | a :: as, j, hm => by
    show md 6 (sw a (ext _ (XK G k u)) _) :: as.map _ = md 6 (sw a (ext _ (fun _ => true)) _) :: as.map _
    rw [val_ext, val_ext, ← sw_wcong (gA G j) a hm.1.2, LibAccKillJunta.kj_big G k 1 u j hm.1.1,
      sw_wcong (gA G j) a hm.1.2, vec_const G k r u as (j + 1) hm.2]

theorem and_xk (G : List BG) (k : Nat) (hk : G.length < 2 * pw3 k) (u : Nat -> Bool) :
    andB (Lk G k * ((G.length + 1) * 1)) (XK G k u) = !(u 0) := by
  rw [← Found.Pnp2553.andR_B, LibAccAndFront.kj_andR G k 1 hk u]
  show (!(u 0) && LibAccAndFront.andR 0 (fun i => !(u (i + 1)))) = !(u 0)
  cases u 0 <;> rfl

/-- **Any function of t MOD_6 linear forms computing AND_n**: n < (2t + 3^k)(t + 1) whenever t < 2 3^k. -/
theorem and_lowerF (n k : Nat) (as : List (Nat -> Nat)) (hk : as.length < 2 * pw3 k) (F : List Nat -> Bool)
    (h : forall x : Nat -> Bool, F (as.map (fun a => md 6 (sw a x n))) = andB n x) :
    n < (2 * as.length + pw3 k) * (as.length + 1) := by
  cases lt_or_add n ((2 * as.length + pw3 k) * (as.length + 1)) with
  | inl hl => exact hl
  | inr hge =>
    have ⟨r, hr⟩ := hge
    subst hr
    exfalso
    have hl : (gsW as).length = as.length := len_map' _ as
    have en : Lk (gsW as) k * (((gsW as).length + 1) * 1) = (2 * as.length + pw3 k) * (as.length + 1) := by
      show (2 * (gsW as).length + pw3 k) * (((gsW as).length + 1) * 1) = _
      rw [hl, Nat.mul_one]
    have hk' : (gsW as).length < 2 * pw3 k := by rw [hl]; exact hk
    have v := vec_const (gsW as) k r (fun _ => true) as 0 (mw_all as)
    rw [en] at v
    have h1 := h (ext ((2 * as.length + pw3 k) * (as.length + 1)) (XK (gsW as) k (fun _ => true)))
    have h2 := h (ext ((2 * as.length + pw3 k) * (as.length + 1)) (fun _ => true))
    rw [v, h2, and_split, and_split] at h1
    have h3 := and_xk (gsW as) k hk' (fun _ => true)
    rw [en] at h3
    rw [h3] at h1
    have h4 : andB ((2 * as.length + pw3 k) * (as.length + 1)) (fun _ => true) = true := Found.Pnp2544.and_ones _
    rw [h4] at h1
    exact Bool.noConfusion h1
end Found.Pnp2556

#print axioms Found.Pnp2556.mw_cons
#print axioms Found.Pnp2556.mw_all
#print axioms Found.Pnp2556.val_ext
#print axioms Found.Pnp2556.vec_const
#print axioms Found.Pnp2556.and_xk
#print axioms Found.Pnp2556.and_lowerF
