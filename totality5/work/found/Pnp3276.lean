/-
  T330 piece 3276. found/Pnp3276 -- chain 3, step C3-7 s4 (18t-7b): one front environment for every prime. The value
  list of the field elements is rng (q + 1) in both cases (vlE for q = k m, vlE2 for q = 1), so the front environment
  envQ q e B t = (rng (q + 1), q + 1, e + 1, e + 1, B, t) depends only on numbers. For every q >= 1 with q + 1 prime and
  a pad of length padNeed, the front program on enc pad (code (envQ q e B t)) is in its domain and outputs the code
  of a list V with SeedOK e B t V q (front_seedOKQ): this is the seed hypothesis of ff_consts at q, by prime_cases,
  front_seedOK (Pnp3264) and front_seedOK2 (Pnp3273).
    * vl_mapmk, AllLt_app, AllLt_mono, rng_lt, vlE, vlE2, envQ, front_seedOKQ.
  CIC dependence: none.
-/
import found.Pnp3273
import found.Pnp3274
namespace Found.Pnp3276
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3116 (vl)
open Found.Pnp3121 (AllLt)
open Found.Pnp3240 (GI)
open Found.Pnp3255 (RSFP)
open Found.Pnp3259 (EW)
open Found.Pnp3260 (padNeed)
open Found.Pnp3262 (FP)

theorem vl_mapmk (q : Nat) : forall l : List Nat, AllLt (q + 1) l -> vl q (l.map (LibMod.mk q)) = l
  | [], _ => rfl
  | x :: l, h => by
    show LibMod.md (q + 1) x :: vl q (l.map (LibMod.mk q)) = x :: l
    rw [LibMod.md_of_lt (LibMod.pos q) h.1, vl_mapmk q l h.2]

theorem AllLt_app (b : Nat) (x : Nat) (hx : x < b) : forall l : List Nat, AllLt b l -> AllLt b (l ++ [x])
  | [], _ => ⟨hx, True.intro⟩
  | _ :: l, h => ⟨h.1, AllLt_app b x hx l h.2⟩

theorem AllLt_mono (b : Nat) : forall l : List Nat, AllLt b l -> AllLt (b + 1) l
  | [], _ => True.intro
  | _ :: l, h => ⟨Nat.lt_succ_of_lt h.1, AllLt_mono b l h.2⟩

theorem rng_lt : forall n : Nat, AllLt n (LibSum.rng n)
  | 0 => True.intro
  | n + 1 => AllLt_app (n + 1) n (Nat.lt_succ_self n) (LibSum.rng n) (AllLt_mono n _ (rng_lt n))

theorem vlE (m : Nat) : vl (LibEulerCrit.k m) (LibLegSum.allZN m) = LibSum.rng (LibEulerCrit.k m + 1) :=
  vl_mapmk _ _ (rng_lt _)

theorem vlE2 : vl 1 Found.Pnp3266.allZ1 = LibSum.rng 2 := vl_mapmk _ _ (rng_lt _)

/-- the front environment of the prime q + 1. -/
def envQ (q e B t : Nat) : Env GI :=
  .cons (LibSum.rng (q + 1)) (.cons (q + 1) (.cons (e + 1) (.cons (e + 1) (.cons B (.cons t .nil)))))

/-- **for every prime the front program outputs a seed list meeting SeedOK.** -/
theorem front_seedOKQ (q e B t : Nat) (pad : List Bool) (X N : Nat) (hq : 1 <= q /\ LibZp.Prime1 q)
    (hX : Nat.le (q + 1) X) (h2 : Nat.le (e + 1) X) (h4 : Nat.le B X) (h5 : Nat.le t X)
    (hN1 : Nat.le (q + 1) N) (hN2 : Nat.le (e + 1) N)
    (hpad : Nat.le (padNeed (q + 1) (e + 1) t (EW X N)) pad.length) :
    RSFP (enc pad (cV (envCode (envQ q e B t)))) /\
    Exists fun V : List (List (List Nat)) => FP (enc pad (cV (envCode (envQ q e B t)))) = cV (vc (.list (.list (.list .nat))) V) /\
      LibAccMixedSeeds.SeedOK e B t V q := by
  match Found.Pnp3274.prime_cases q hq.1 hq.2 with
  | Or.inl e1 =>
    subst e1
    exact Found.Pnp3273.front_seedOK2 (envQ 1 e B t) pad X N e vlE2.symm rfl rfl rfl hX h2 h2 h4 h5 hN1 hN2 hpad
  | Or.inr ⟨m, em⟩ =>
    subst em
    exact Found.Pnp3264.front_seedOK m hq.2 hq.1 (envQ (LibEulerCrit.k m) e B t) pad X N e (vlE m).symm rfl rfl rfl
      hX h2 h2 h4 h5 hN1 hN2 hpad

end Found.Pnp3276

#print axioms Found.Pnp3276.vl_mapmk
#print axioms Found.Pnp3276.AllLt_app
#print axioms Found.Pnp3276.AllLt_mono
#print axioms Found.Pnp3276.rng_lt
#print axioms Found.Pnp3276.vlE
#print axioms Found.Pnp3276.vlE2
#print axioms Found.Pnp3276.front_seedOKQ
