/-
  T330 piece 2695. found/Pnp2695 -- W53s attack (s7b-3e): gates that read their form mod 2 never separate AND.
  For r = |gs| gates take the r + 1 columns of the first r + 1 inputs as vectors in F_2^r: they have a nontrivial
  dependency c (LibAccDepModP.dep_modp with p = 2, window 4). Switching off the inputs i <= r with c i = 1 gives a
  0/1 point x with a zero (zero_x); every form loses the sum of c i a_i over i <= r, which is even (lsum_split), so its
  value mod 2 is unchanged (md2_eq). Gates that read their form only mod 2 then take the same value at x as at the
  all-ones point (val2n), and the gate list does not separate AND once N > |gs| (sep2n_fail). Like Pnp2692 this is a
  value matching in the linear range |gs| < N; the superpolynomial target of W53s (|gs| far above N) needs the shifts
  that the gate functions tolerate.
    * nthG, mem_nthG, natS_snoc, xc, term_eq, ar, lsum_low, le_dest, xc_hi, lsum_high, lsum_split, md2_eq, zero_x, val2n, sep2n_fail.
  CIC dependence: none.
-/
import found.Pnp2683
import lib.acc.AccDepModP
import lib.F2Data
namespace Found.Pnp2695
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2678 (Sep)
open Found.Pnp2683 (ValSol)
open LibAccDepModP (natS)

/-- Gate j of the list (a dummy gate past the end). -/
def nthG : List Gate -> Nat -> Gate
  | [], _ => (fun _ => 0, fun _ => false)
  | g :: _, 0 => g
  | _ :: gs, j + 1 => nthG gs j

theorem mem_nthG : forall (gs : List Gate) (g : Gate), List.Mem g gs -> Exists fun j => j < gs.length /\ nthG gs j = g
  | _ :: _, _, .head _ => ⟨0, Nat.zero_lt_succ _, rfl⟩
  | _ :: gs, g, .tail _ h => match mem_nthG gs g h with
    | ⟨j, hj, e⟩ => ⟨j + 1, Nat.succ_lt_succ hj, e⟩

theorem natS_snoc (f : Nat -> Nat) : forall (l : List Nat) (n : Nat), natS f (l ++ [n]) = natS f l + f n
  | [], n => (Nat.zero_add (f n)).symm.trans (Nat.add_comm 0 (f n) ▸ rfl)
  | a :: l, n => by
    show f a + natS f (l ++ [n]) = f a + natS f l + f n
    rw [natS_snoc f l n, Nat.add_assoc]

/-- Switch off the inputs i < m with c i ≠ 0. -/
def xc (c : Nat -> Nat) (m : Nat) (i : Nat) : Bool := cond (Nat.blt i m) (Nat.beq (c i) 0) true

theorem term_eq (c : Nat -> Nat) (m : Nat) (a : Nat -> Nat) (hc : forall i, c i < 2) (i : Nat) (hi : i < m) :
    cond (xc c m i) (a i) 0 + c i * a i = a i := by
  have hb : Nat.blt i m = true := Nat.ble_eq_true_of_le hi
  show cond (cond (Nat.blt i m) (Nat.beq (c i) 0) true) (a i) 0 + c i * a i = a i
  rw [hb]
  have h2 := hc i
  cases e : c i with
  | zero => show a i + 0 * a i = a i; exact (congrArg (a i + ·) (Nat.zero_mul (a i))).trans (Nat.add_zero (a i))
  | succ k =>
    cases k with
    | zero => show 0 + 1 * a i = a i; rw [Nat.one_mul, Nat.zero_add]
    | succ k' => rw [e] at h2; exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h2)) (Nat.not_lt_zero k')

theorem ar (X B C D E : Nat) (h : B + D = E) : X + B + (C + D) = X + C + E := by
  rw [<- h]
  lib_nat

theorem lsum_low (c : Nat -> Nat) (m : Nat) (a : Nat -> Nat) (hc : forall i, c i < 2) : forall n, n ≤ m ->
    lsum a (xc c m) n + natS (fun i => c i * a i) (LibSum.rng n) = lsum a (fun _ => true) n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a (xc c m) n + cond (xc c m n) (a n) 0 + natS (fun i => c i * a i) (LibSum.rng n ++ [n]) =
      lsum a (fun _ => true) n + a n
    rw [natS_snoc, <- lsum_low c m a hc n (Nat.le_of_succ_le h)]
    exact ar _ _ _ _ _ (term_eq c m a hc n h)

theorem le_dest {m : Nat} : forall {N : Nat}, m ≤ N -> Exists fun k => m + k = N
  | _, .refl => ⟨0, rfl⟩
  | _, .step h => match le_dest h with
    | ⟨k, hk⟩ => ⟨k + 1, congrArg Nat.succ hk⟩

theorem xc_hi (c : Nat -> Nat) (m d : Nat) : xc c m (m + d) = true := by
  show cond (Nat.blt (m + d) m) _ true = true
  have hb : Nat.blt (m + d) m = false := by
    cases eb : Nat.blt (m + d) m with
    | false => rfl
    | true =>
      exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right m d)) (Nat.le_of_ble_eq_true eb))
        (Nat.not_succ_le_self m)
  rw [hb]
  rfl

theorem lsum_high (c : Nat -> Nat) (m : Nat) (a : Nat -> Nat) (S : Nat)
    (h0 : lsum a (xc c m) m + S = lsum a (fun _ => true) m) :
    forall d, lsum a (xc c m) (m + d) + S = lsum a (fun _ => true) (m + d)
  | 0 => h0
  | d + 1 => by
    show lsum a (xc c m) (m + d) + cond (xc c m (m + d)) (a (m + d)) 0 + S = lsum a (fun _ => true) (m + d) + a (m + d)
    rw [xc_hi c m d, <- lsum_high c m a S h0 d]
    show lsum a (xc c m) (m + d) + a (m + d) + S = lsum a (xc c m) (m + d) + S + a (m + d)
    rw [Nat.add_right_comm]

theorem lsum_split (c : Nat -> Nat) (m N : Nat) (a : Nat -> Nat) (hc : forall i, c i < 2) (h : m ≤ N) :
    lsum a (xc c m) N + natS (fun i => c i * a i) (LibSum.rng m) = lsum a (fun _ => true) N :=
  match le_dest h with
  | ⟨d, hd⟩ => hd ▸ lsum_high c m a _ (lsum_low c m a hc m (Nat.le_refl m)) d

theorem two_pos : 0 < 2 := Nat.zero_lt_succ 1

theorem md2_eq (u S : Nat) (h : md 2 S = 0) : md 2 (u + S) = md 2 u := by
  rw [<- LibMod.md_add_r two_pos u S, h]
  rfl

theorem zero_x (c : Nat -> Nat) (m : Nat) (i : Nat) (hi : i < m) (h : c i ≠ 0) : xc c m i = false := by
  have hb : Nat.blt i m = true := Nat.ble_eq_true_of_le hi
  show cond (Nat.blt i m) (Nat.beq (c i) 0) true = false
  rw [hb]
  cases e : c i with
  | zero => exact absurd e h
  | succ k => rfl

/-- **Value matching for gates that read their form mod 2.** -/
theorem val2n (N : Nat) (gs : List Gate) (hp2 : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (hN : gs.length + 1 ≤ N) : ValSol N gs := by
  obtain ⟨c, hc, ⟨i0, hi0, hc0⟩, hdep⟩ := LibAccDepModP.dep_modp 1 (Nat.le_refl 1) LibF2Data.prime1_one gs.length
    (fun i j => (nthG gs j).1 i)
  refine ⟨xc c (gs.length + 1), ⟨i0, Nat.lt_of_lt_of_le hi0 hN, zero_x c _ i0 hi0 hc0⟩, fun g hg => ?_⟩
  obtain ⟨j, hj, e⟩ := mem_nthG gs g hg
  have hs := lsum_split c (gs.length + 1) N g.1 hc hN
  have hd : md 2 (natS (fun i => c i * g.1 i) (LibSum.rng (gs.length + 1))) = 0 := by
    have := hdep j hj
    rw [e] at this
    exact this
  rw [Found.Pnp2661.per_md 2 g.2 (hp2 g hg) (lsum g.1 _ N), Found.Pnp2661.per_md 2 g.2 (hp2 g hg) (lsum g.1 (fun _ => true) N),
    <- hs, md2_eq _ _ hd]

/-- **Gates reading their form mod 2 never separate AND once N > |gs|.** -/
theorem sep2n_fail (N : Nat) (gs : List Gate) (hp2 : forall g, List.Mem g gs -> forall v, g.2 (v + 2) = g.2 v)
    (hN : gs.length + 1 ≤ N) : Not (Sep N gs) :=
  Found.Pnp2683.val_not_sep N gs (val2n N gs hp2 hN)

end Found.Pnp2695

#print axioms Found.Pnp2695.mem_nthG
#print axioms Found.Pnp2695.natS_snoc
#print axioms Found.Pnp2695.term_eq
#print axioms Found.Pnp2695.ar
#print axioms Found.Pnp2695.lsum_low
#print axioms Found.Pnp2695.le_dest
#print axioms Found.Pnp2695.xc_hi
#print axioms Found.Pnp2695.lsum_high
#print axioms Found.Pnp2695.lsum_split
#print axioms Found.Pnp2695.two_pos
#print axioms Found.Pnp2695.md2_eq
#print axioms Found.Pnp2695.zero_x
#print axioms Found.Pnp2695.val2n
#print axioms Found.Pnp2695.sep2n_fail
