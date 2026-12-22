/-
  T330 piece 2482. found/Pnp2482 -- W37 tool (z), step 1: pair restrictions keep inner product.
  Walls avoided: W46 (the restriction is an exact projection, no approximation); first step of moving the bottom layer of
  W43 (AND / OR of literals of any fan-in) into the exact class.
  A pair restriction is a list rs of m entries, none (the pair stays alive) or some (b0, b1) (both bits fixed). tau rs
  sends the bits of the m pairs to constants or to the bits of the alive pairs, renumbered in order; it is a projection
  in the sense of Pnp2478 (RangeOK (dbl (alive rs)), range_tau). Inner product survives it exactly (ip_tau):
    IP_m(tv y o tau rs) = cnst rs xor IP_(alive rs)(y),
  so a sum of B characters for IP_m gives a sum of B + 1 characters for IP_(alive rs) (ip_restrict), and
  4^(alive rs) <= B + 2.
    * sh2, tau, alive, cnst, tv_sh2, ipB_pt, xor_lc, xor_as, ip_tau, dbl_succ, sr_sh2, sr_tau, range_tau, ip_restrict.
  CIC dependence: none.
-/
import found.Pnp2480
import lib.Semi
namespace Found.Pnp2482
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (chiF emb shx)
open Found.Pnp2469 (E sumF)
open Found.Pnp2475 (dbl ipB ipT tab_ip ip_rank tab_pm)
open Found.Pnp2478 (tv RangeOK mapSub sumF_sub len_sub)

def sh2 : Sum Bool Nat -> Sum Bool Nat
  | Sum.inl b => Sum.inl b
  | Sum.inr j => Sum.inr (j + 2)

/-- The projection of a pair restriction. -/
def tau : List (Option (Prod Bool Bool)) -> Nat -> Sum Bool Nat
  | [], _ => Sum.inl false
  | none :: _, 0 => Sum.inr 0
  | none :: _, 1 => Sum.inr 1
  | none :: rs, i + 2 => sh2 (tau rs i)
  | some p :: _, 0 => Sum.inl p.1
  | some p :: _, 1 => Sum.inl p.2
  | some _ :: rs, i + 2 => tau rs i

def alive : List (Option (Prod Bool Bool)) -> Nat
  | [] => 0
  | none :: rs => alive rs + 1
  | some _ :: rs => alive rs

def cnst : List (Option (Prod Bool Bool)) -> Bool
  | [] => false
  | none :: rs => cnst rs
  | some p :: rs => xor (p.1 && p.2) (cnst rs)

theorem tv_sh2 (y : Nat -> Bool) (t : Sum Bool Nat) : tv y (sh2 t) = tv (shx (shx y)) t := by
  cases t <;> rfl

theorem ipB_pt (k : Nat) (f g : Nat -> Bool) (h : forall j, f j = g j) : ipB k f = ipB k g :=
  Found.Pnp2480.ipB_congr k f g (fun j _ => h j)

theorem xor_lc (a b c : Bool) : xor a (xor b c) = xor b (xor a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_as (a b c : Bool) : xor a (xor b c) = xor (xor a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **Inner product under a pair restriction.** -/
theorem ip_tau : forall (rs : List (Option (Prod Bool Bool))) (y : Nat -> Bool),
    ipB rs.length (fun i => tv y (tau rs i)) = xor (cnst rs) (ipB (alive rs) y)
  | [], _ => rfl
  | none :: rs, y => by
    show xor (y 0 && y 1) (ipB rs.length (shx (shx (fun i => tv y (tau (none :: rs) i))))) =
      xor (cnst rs) (xor (y 0 && y 1) (ipB (alive rs) (shx (shx y))))
    have e : ipB rs.length (shx (shx (fun i => tv y (tau (none :: rs) i)))) =
        ipB rs.length (fun i => tv (shx (shx y)) (tau rs i)) :=
      ipB_pt _ _ _ (fun j => tv_sh2 y (tau rs j))
    rw [e, ip_tau rs (shx (shx y)), xor_lc]
  | some p :: rs, y => by
    show xor (p.1 && p.2) (ipB rs.length (shx (shx (fun i => tv y (tau (some p :: rs) i))))) =
      xor (xor (p.1 && p.2) (cnst rs)) (ipB (alive rs) y)
    have e : ipB rs.length (shx (shx (fun i => tv y (tau (some p :: rs) i)))) =
        ipB rs.length (fun i => tv y (tau rs i)) := ipB_pt _ _ _ (fun _ => rfl)
    rw [e, ip_tau rs y]
    exact xor_as (p.1 && p.2) (cnst rs) (ipB (alive rs) y)

theorem dbl_succ (a : Nat) : dbl (a + 1) = dbl a + 2 := rfl

theorem sr_sh2 (a : Nat) (t : Sum Bool Nat) (h : Found.Pnp2480.SR (dbl a) t) : Found.Pnp2480.SR (dbl (a + 1)) (sh2 t) := by
  cases t with
  | inl _ => exact True.intro
  | inr j => exact Nat.add_lt_add_right h 2

theorem sr_tau : forall (rs : List (Option (Prod Bool Bool))) (i : Nat), Found.Pnp2480.SR (dbl (alive rs)) (tau rs i)
  | [], _ => True.intro
  | none :: rs, 0 => show 0 < dbl (alive rs) + 2 from Nat.lt_of_lt_of_le (Nat.succ_pos 1) (Nat.le_add_left 2 _)
  | none :: rs, 1 => show 1 < dbl (alive rs) + 2 from Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 _)
  | none :: rs, i + 2 => sr_sh2 (alive rs) (tau rs i) (sr_tau rs i)
  | some _ :: _, 0 => True.intro
  | some _ :: _, 1 => True.intro
  | some _ :: rs, i + 2 => sr_tau rs i

theorem range_tau (rs : List (Option (Prod Bool Bool))) (N : Nat) : RangeOK (dbl (alive rs)) N (tau rs) :=
  Found.Pnp2480.range_of _ N _ (sr_tau rs)

/-- **IP survives pair restrictions in the F_3 character measure.** -/
theorem ip_restrict (rs : List (Option (Prod Bool Bool))) (Ls : List (Prod Z3 (Nat -> Bool)))
    (hs : forall x : Nat -> Bool, emb (ipB rs.length x) = sumF (dbl rs.length) Ls x) :
    2 ^ dbl (alive rs) <= Ls.length + 2 := by
  have h1 : forall y : Nat -> Bool, emb (xor (cnst rs) (ipB (alive rs) y)) =
      sumF (dbl (alive rs)) (mapSub (dbl rs.length) (tau rs) Ls) y := by
    intro y
    rw [← ip_tau rs y, hs, sumF_sub (dbl (alive rs)) (dbl rs.length) y (tau rs) (range_tau rs _) Ls]
  have hl : (mapSub (dbl rs.length) (tau rs) Ls).length = Ls.length := len_sub _ _ Ls
  cases ec : cnst rs with
  | false =>
    have h2 : forall y : Nat -> Bool, emb (ipB (alive rs) y) =
        sumF (dbl (alive rs)) (mapSub (dbl rs.length) (tau rs) Ls) y := fun y => by
      have q := h1 y; rw [ec] at q; rw [← q]
      generalize ipB (alive rs) y = t; cases t <;> rfl
    have e := tab_pm (dbl (alive rs)) _ (fun y => ipB (alive rs) y) h2
    rw [tab_ip] at e
    have r := ip_rank (alive rs) _ e.symm
    have l1 : ((a1, E) :: mapSub (dbl rs.length) (tau rs) Ls).length = Ls.length + 1 := by
      show (mapSub (dbl rs.length) (tau rs) Ls).length + 1 = _; rw [hl]
    rw [l1] at r
    exact Nat.le_trans r (Nat.le_succ _)
  | true =>
    have h2 : forall y : Nat -> Bool, emb (ipB (alive rs) y) =
        sumF (dbl (alive rs)) ((a1, E) :: Found.Pnp2469.scale a2 (mapSub (dbl rs.length) (tau rs) Ls)) y := fun y => by
      have q := h1 y
      rw [ec] at q
      show emb (ipB (alive rs) y) = zadd (zmul a1 (chiF (dbl (alive rs)) E y))
        (sumF (dbl (alive rs)) (Found.Pnp2469.scale a2 (mapSub (dbl rs.length) (tau rs) Ls)) y)
      rw [Found.Pnp2469.chiE, Found.Pnp2469.sumF_scale, ← q]
      generalize ipB (alive rs) y = t; cases t <;> rfl
    have e := tab_pm (dbl (alive rs)) _ (fun y => ipB (alive rs) y) h2
    rw [tab_ip] at e
    have r := ip_rank (alive rs) _ e.symm
    have l1 : ((a1, E) :: (a1, E) :: Found.Pnp2469.scale a2 (mapSub (dbl rs.length) (tau rs) Ls)).length =
        Ls.length + 2 := by
      show (Found.Pnp2469.scale a2 (mapSub (dbl rs.length) (tau rs) Ls)).length + 1 + 1 = _
      rw [Found.Pnp2469.len_scale, hl]
    rw [l1] at r
    exact r

end Found.Pnp2482

#print axioms Found.Pnp2482.tv_sh2
#print axioms Found.Pnp2482.ipB_pt
#print axioms Found.Pnp2482.xor_lc
#print axioms Found.Pnp2482.xor_as
#print axioms Found.Pnp2482.ip_tau
#print axioms Found.Pnp2482.dbl_succ
#print axioms Found.Pnp2482.sr_sh2
#print axioms Found.Pnp2482.sr_tau
#print axioms Found.Pnp2482.range_tau
#print axioms Found.Pnp2482.ip_restrict
