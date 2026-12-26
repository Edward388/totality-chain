/-
  T330 piece 3074. found/Pnp3074 -- chain 3, step C3-7 s4 (TLA9f-11, route R2): the seed search as one TL term.
  T0 is the Frobenius test of Pnp3068 with the candidate (the negated lower coefficients ng) as its free variable and
  the other parameters weakened (Pnp2987). Renamed into the step context of findT (Pnp3070), its value depends only on
  the head (agree_fS, den_ren), so seedT l d = findT l d (ren T0 fS) means: the first candidate in l passing the test
  (den_seedT). A found candidate passes the Frobenius test and lies in l (seed_ok), and if some candidate in l passes,
  the search finds one (seed_some).
    * wk, T0, fS, agree_fS, seedT, den_seedT, seed_ok, seed_some.
  CIC dependence: none.
-/
import found.Pnp3068
import found.Pnp3070
import found.Pnp2987
namespace Found.Pnp3074
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn Agree ren wk1 den_ren den_wk1)
open Found.Pnp3068 (frobS frobT frobT_iff)
open Found.Pnp3070 (findS findT GFd SFd den_findT find_ok find_some)

variable {G : List Ty}

abbrev LN : Ty := .list .nat

def wk {t : Ty} (e : Tm G t) : Tm (LN :: G) t := ren e (wk1 LN)

/-- the Frobenius test with the candidate as variable 0. -/
def T0 (k p : Tm G .nat) (xv z one : Tm G LN) : Tm (LN :: G) .bool :=
  frobT (wk k) (wk xv) (.var .z) (wk p) (wk z) (wk one)

def fS : Rn (LN :: G) (GFd G)
  | _, .z => .s .z
  | _, .s v => .s (.s (.s v))

theorem agree_fS (r : Env G) (c : List Nat) (s : Ty.D SFd) (tl : List (List Nat)) :
    Agree (fS (G := G)) (Env.cons (t := LN) c r) (Env.cons (t := SFd) s (Env.cons (t := LN) c (Env.cons (t := .list LN) tl r))) :=
  fun _ v => match v with
    | .z => rfl
    | .s _ => rfl

/-- the seed search. -/
def seedT (k p : Tm G .nat) (xv z one : Tm G LN) (l : Tm G (.list LN)) (d : Tm G LN) : Tm G SFd :=
  findT l d (ren (T0 k p xv z one) fS)

/-- **the seed search is the first candidate passing the test.** -/
theorem den_seedT (k p : Tm G .nat) (xv z one : Tm G LN) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G) :
    den (seedT k p xv z one l d) r = findS (fun c => den (T0 k p xv z one) (Env.cons (t := LN) c r)) (den d r) (den l r) :=
  den_findT l d _ r _ (fun s c tl => den_ren (T0 k p xv z one) fS (Env.cons (t := LN) c r) _ (agree_fS r c s tl))

theorem frob_congr (p1 p2 : Nat) (c : List Nat) (z1 z2 o1 o2 x1 x2 : List Nat) (k1 k2 : Nat)
    (h1 : p1 = p2) (h2 : z1 = z2) (h3 : o1 = o2) (h4 : x1 = x2) (h5 : k1 = k2) :
    (frobS p1 c z1 o1 x1 k1 = x1) <-> (frobS p2 c z2 o2 x2 k2 = x2) := by
  subst h1; subst h2; subst h3; subst h4; subst h5
  exact Iff.rfl

/-- the test at a candidate c means the Frobenius identity for c. -/
theorem T0_iff (k p : Tm G .nat) (xv z one : Tm G LN) (r : Env G) (hp : Nat.lt 0 (den p r)) (c : List Nat) :
    den (T0 k p xv z one) (Env.cons (t := LN) c r) = true <->
      frobS (den p r) c (den z r) (den one r) (den xv r) (den k r) = den xv r := by
  have hp' : Nat.lt 0 (den (wk p) (Env.cons (t := LN) c r)) := (den_wk1 LN p r c).symm ▸ hp
  have q := frobT_iff (wk k) (wk xv) (.var .z) (wk p) (wk z) (wk one) (Env.cons (t := LN) c r) hp'
  have e1 : den (wk k) (Env.cons (t := LN) c r) = den k r := den_wk1 LN k r c
  have e2 : den (wk xv) (Env.cons (t := LN) c r) = den xv r := den_wk1 LN xv r c
  have e3 : den (wk p) (Env.cons (t := LN) c r) = den p r := den_wk1 LN p r c
  have e4 : den (wk z) (Env.cons (t := LN) c r) = den z r := den_wk1 LN z r c
  have e5 : den (wk one) (Env.cons (t := LN) c r) = den one r := den_wk1 LN one r c
  exact q.trans (frob_congr _ _ c _ _ _ _ _ _ _ _ e3 e4 e5 e2 e1)

/-- **a found seed passes the Frobenius test and lies in the list.** -/
theorem seed_ok (k p : Tm G .nat) (xv z one : Tm G LN) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hp : Nat.lt 0 (den p r)) (g : List Nat) (h : den (seedT k p xv z one l d) r = (true, g)) :
    frobS (den p r) g (den z r) (den one r) (den xv r) (den k r) = den xv r /\ List.Mem g (den l r) := by
  rw [den_seedT] at h
  have q := find_ok _ _ _ g h
  exact And.intro ((T0_iff k p xv z one r hp g).mp q.1) q.2

/-- **if some candidate passes, the search finds one.** -/
theorem seed_some (k p : Tm G .nat) (xv z one : Tm G LN) (l : Tm G (.list LN)) (d : Tm G LN) (r : Env G)
    (hp : Nat.lt 0 (den p r)) (g : List Nat) (hg : List.Mem g (den l r))
    (hF : frobS (den p r) g (den z r) (den one r) (den xv r) (den k r) = den xv r) :
    (den (seedT k p xv z one l d) r).1 = true := by
  rw [den_seedT]
  exact find_some _ _ _ g hg ((T0_iff k p xv z one r hp g).mpr hF)

end Found.Pnp3074

#print axioms Found.Pnp3074.agree_fS
#print axioms Found.Pnp3074.den_seedT
#print axioms Found.Pnp3074.frob_congr
#print axioms Found.Pnp3074.T0_iff
#print axioms Found.Pnp3074.seed_ok
#print axioms Found.Pnp3074.seed_some
