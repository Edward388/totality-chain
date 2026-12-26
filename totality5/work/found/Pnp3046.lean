/-
  T330 piece 3046. found/Pnp3046 -- chain 3, step C3-7 s4 (TLA9c): the largest MOD exponent maxEF fac f of a formula
  from its bit code by TL terms. A MOD gate contributes facMaxE (fac m), which depends on the modulus m read from the
  code. All moduli are at most a fixed M, so the values for m = 0..M form a constant table tabE fac M (a list of
  numerals natsT, den_natsT) and a gate looks its value up (nthNT, den_nthNT, tab_nth). meOps is the algebra:
  maxN for a MOD gate and for list cons (maxNT, den_maxNT). Its meaning is maxEF fac f when every modulus is in the
  table (sem_me, ModsOK), so meT bits = maxEF fac f when the bits are encA f [] and every modulus is at most M
  (den_meT).
    * numT, den_numT, natsT, den_natsT, nthD, nthNT, den_nthNT, listOf, tail_drop, nth_cons, tab_nth, tabE,
      maxN_eq, maxNT, den_maxNT, meOps, sem_me, semL_me, mods_mono, modsL_mono, meT, den_meT.
  CIC dependence: none.
-/
import found.Pnp3044
import lib.acc.AccPrimeList
namespace Found.Pnp3046
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (bleT den_ble)
open Found.Pnp2989 (hdT tlT den_hd)
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA)
open Found.Pnp3023 (tkA semA semL run_tkA)
open Found.Pnp3025 (Ops alOf runT den_runT)
open Found.Pnp3031 (toksT den_toks)
open LibAccPrimeList (maxN maxEF maxEL facMaxE ModsOK ModsOKL)

/-- a numeral. -/
def numT {H : List Ty} : Nat -> Tm H .nat
  | 0 => .zero
  | n + 1 => .succ (numT n)

theorem den_numT {H : List Ty} (r : Env H) : forall n : Nat, den (numT n) r = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (den_numT r n)

/-- a constant list of numbers. -/
def natsT {H : List Ty} : List Nat -> Tm H (.list .nat)
  | [] => .nil
  | x :: l => .cons (numT x) (natsT l)

theorem den_natsT {H : List Ty} (r : Env H) : forall l : List Nat, den (natsT l) r = l
  | [] => rfl
  | x :: l => congr (congrArg List.cons (den_numT r x)) (den_natsT r l)

/-- the i-th entry (0 past the end). -/
def nthD (a : List Nat) (i : Nat) : Nat := lcase 0 (fun x _ => x) (nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i)

def nthNT {H : List Ty} (a : Tm H (.list .nat)) (i : Tm H .nat) : Tm H .nat := hdT .zero (.natrec i a (tlT (.var .z)))

theorem den_nthNT {H : List Ty} (a : Tm H (.list .nat)) (i : Tm H .nat) (r : Env H) :
    den (nthNT a i) r = nthD (den a r) (den i r) := rfl

def dropD (a : List Nat) (i : Nat) : List Nat := nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i

theorem tail_drop : forall (i : Nat) (x : Nat) (l : List Nat), dropD (x :: l) (i + 1) = dropD l i
  | 0, _, _ => rfl
  | i + 1, x, l => congrArg (lcase [] (fun _ tl => tl)) (tail_drop i x l)

theorem nth_cons (x : Nat) (l : List Nat) (i : Nat) : nthD (x :: l) (i + 1) = nthD l i :=
  congrArg (lcase 0 (fun x _ => x)) (tail_drop i x l)

/-- the values g s, g (s + 1), ..., g (s + k - 1). -/
def listOf (g : Nat -> Nat) : Nat -> Nat -> List Nat
  | _, 0 => []
  | s, k + 1 => g s :: listOf g (s + 1) k

theorem tab_nth (g : Nat -> Nat) : forall (k s i : Nat), i + 1 <= k -> nthD (listOf g s k) i = g (s + i)
  | 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _, 0, _ => rfl
  | k + 1, s, i + 1, h =>
    (nth_cons (g s) (listOf g (s + 1) k) i).trans
      ((tab_nth g k (s + 1) i (Nat.le_of_succ_le_succ h)).trans (congrArg g (Nat.succ_add s i)))

/-- the table of facMaxE (fac m) for m = 0..M. -/
def tabE (fac : Nat -> List (Nat × Nat)) (M : Nat) : List Nat := listOf (fun m => facMaxE (fac m)) 0 (M + 1)

theorem tabE_ok (fac : Nat -> List (Nat × Nat)) (M m : Nat) (h : m <= M) : nthD (tabE fac M) m = facMaxE (fac m) :=
  (tab_nth _ (M + 1) 0 m (Nat.succ_le_succ h)).trans (congrArg (fun j => facMaxE (fac j)) (Nat.zero_add m))

theorem maxN_eq (x y : Nat) : bite y x (Nat.ble x y) = maxN x y := by
  show bite y x (Nat.ble x y) = (match Nat.ble x y with | true => y | false => x)
  generalize Nat.ble x y = b
  cases b <;> rfl

def maxNT {H : List Ty} (a b : Tm H .nat) : Tm H .nat := .ite (bleT a b) b a

theorem den_maxNT {H : List Ty} (a b : Tm H .nat) (r : Env H) : den (maxNT a b) r = maxN (den a r) (den b r) := by
  show bite (den b r) (den a r) (den (bleT a b) r) = _
  rw [den_ble]
  exact maxN_eq _ _

variable {G : List Ty}

/-- the largest-exponent algebra over a constant table L. -/
def meOps (L : List Nat) : Ops G .nat :=
  { opVar := .zero, opNeg := .var .z, opAnd := .var .z, opOr := .var .z,
    opMod := maxNT (nthNT (natsT L) (.var (.s .z))) (.var .z), opNil := .zero,
    opCons := maxNT (.var .z) (.var (.s .z)), opDflt := .zero }

theorem mod_eq (L : List Nat) (r : Env G) (m v : Nat) :
    den (maxNT (H := .nat :: .nat :: G) (nthNT (natsT L) (.var (.s .z))) (.var .z)) (.cons (t := .nat) v (.cons (t := .nat) m r))
      = maxN (nthD L m) v :=
  (den_maxNT (H := .nat :: .nat :: G) _ _ _).trans
    (congrArg (fun a => maxN (nthD a m) v) (den_natsT (H := .nat :: .nat :: G) _ L))

mutual
theorem sem_me (fac : Nat -> List (Nat × Nat)) (L : List Nat) (r : Env G) :
    forall f : AF, ModsOK (fun m => nthD L m = facMaxE (fac m)) f -> semA (alOf (meOps L) r) f = maxEF fac f
  | .var _, _ => rfl
  | .neg f, h => sem_me fac L r f h
  | .andG l, h => semL_me fac L r l h
  | .orG l, h => semL_me fac L r l h
  | .modG m l, h => (mod_eq L r m _).trans
      (congr (congrArg maxN h.1) (semL_me fac L r l h.2))
theorem semL_me (fac : Nat -> List (Nat × Nat)) (L : List Nat) (r : Env G) :
    forall l : AFL, ModsOKL (fun m => nthD L m = facMaxE (fac m)) l -> semL (alOf (meOps L) r) l = maxEL fac l
  | .nil, _ => rfl
  | .cons f l, h => (den_maxNT (H := .nat :: .nat :: G) (.var .z) (.var (.s .z))
      (.cons (t := .nat) (semA (alOf (meOps L) r) f) (.cons (t := .nat) (semL (alOf (meOps L) r) l) r))).trans
      (congr (congrArg maxN (sem_me fac L r f h.1)) (semL_me fac L r l h.2))
end

mutual
theorem mods_mono (P Q : Nat -> Prop) (hPQ : forall m, P m -> Q m) : forall f : AF, ModsOK P f -> ModsOK Q f
  | .var _, _ => True.intro
  | .neg f, h => mods_mono P Q hPQ f h
  | .andG l, h => modsL_mono P Q hPQ l h
  | .orG l, h => modsL_mono P Q hPQ l h
  | .modG m l, h => ⟨hPQ m h.1, modsL_mono P Q hPQ l h.2⟩
theorem modsL_mono (P Q : Nat -> Prop) (hPQ : forall m, P m -> Q m) : forall l : AFL, ModsOKL P l -> ModsOKL Q l
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mods_mono P Q hPQ f h.1, modsL_mono P Q hPQ l h.2⟩
end

/-- the largest MOD exponent of the formula whose code is bits. -/
def meT (L : List Nat) (bits : Tm G (.list .bool)) : Tm G .nat := hdT .zero (runT (meOps L) (toksT bits) .nil)

/-- **the largest MOD exponent from the bit code, by TL terms.** -/
theorem den_meT (fac : Nat -> List (Nat × Nat)) (M : Nat) (bits : Tm G (.list .bool)) (r : Env G) (f : AF)
    (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (meT (tabE fac M) bits) r = maxEF fac f := by
  rw [meT, den_hd, den_runT, den_toks bits r f hb]
  refine (congrArg (fun L : List (Ty.D .nat) => lcase (den (Tm.zero (G := G)) r) (fun x _ => x) L)
    (run_tkA (alOf (meOps (tabE fac M)) r) f [] [])).trans ?_
  exact sem_me fac (tabE fac M) r f (mods_mono _ _ (fun m h => tabE_ok fac M m h) f hm)

end Found.Pnp3046

#print axioms Found.Pnp3046.den_numT
#print axioms Found.Pnp3046.den_natsT
#print axioms Found.Pnp3046.den_nthNT
#print axioms Found.Pnp3046.tail_drop
#print axioms Found.Pnp3046.nth_cons
#print axioms Found.Pnp3046.tab_nth
#print axioms Found.Pnp3046.tabE_ok
#print axioms Found.Pnp3046.maxN_eq
#print axioms Found.Pnp3046.den_maxNT
#print axioms Found.Pnp3046.mod_eq
#print axioms Found.Pnp3046.sem_me
#print axioms Found.Pnp3046.semL_me
#print axioms Found.Pnp3046.mods_mono
#print axioms Found.Pnp3046.modsL_mono
#print axioms Found.Pnp3046.den_meT
