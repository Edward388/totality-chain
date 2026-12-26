/-
  T330 piece 3126. found/Pnp3126 -- chain 3, step C3-7 s4 (TLA9f-14b, route R2): the zero test and the no-divisor
  test of the value-list irreducibility test (Pnp3118) as TL terms. allZT is a listrec with natcase on each entry
  (den_allZT = allZN). For a candidate divisor mb = g0 :: g (value list, monic with implicit top 1) the negated
  coefficients are mapMT (scalT mb (pred p)) p, and the remainder of h by mb ++ [1] is remT (Pnp3124) with d = lenT mb;
  noDivT runs over the list of candidates carrying (h, p) in its state and fails as soon as one remainder is zero
  (den_noDivT = noDivN q h M, every candidate nonempty).
    * allZT, den_allZT, NE, SN, GN, ngT, stepN, noDivT, nd_run, den_noDivT.
  CIC dependence: none.
-/
import found.Pnp3124
import found.Pnp3118
namespace Found.Pnp3126
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (predT den_pred)
open Found.Pnp2989 (lenT den_len)
open Found.Pnp3055 (mapMT den_mapMT mapMd mapMod_md)
open Found.Pnp3057 (mulL scalT den_scalT)
open Found.Pnp3116 (divN)
open Found.Pnp3118 (allZN noDivN)
open Found.Pnp3124 (remT rem_divT)

section
variable {G : List Ty}

/-- every entry is zero. -/
def allZT (l : Tm G (.list .nat)) : Tm G .bool :=
  .listrec l .tt (.ite (.natcase (.var (.s .z)) .tt .ff) (.var .z) .ff)

theorem az_run (r : Env G) : forall l : List Nat,
    lrec true (fun a tl s => den (G := .bool :: .nat :: .list .nat :: G) (.ite (.natcase (.var (.s .z)) .tt .ff) (.var .z) .ff)
      (.cons (t := .bool) s (.cons (t := .nat) a (.cons (t := .list .nat) tl r)))) l = allZN l
  | [] => rfl
  | a :: l => by
    rw [show allZN (a :: l) = cond (Nat.beq a 0) (allZN l) false from rfl, <- az_run r l]
    cases a with
    | zero => rfl
    | succ k => rfl

theorem den_allZT (l : Tm G (.list .nat)) (r : Env G) : den (allZT l) r = allZN (den l r) := az_run r (den l r)

/-- every candidate is nonempty. -/
def NE : List (List Nat) -> Prop
  | [] => True
  | v :: M => v.length > 0 /\ NE M

/-- the state (ok, (h, p)). -/
abbrev SN : Ty := .prod .bool (.prod (.list .nat) .nat)
abbrev GN (G : List Ty) : List Ty := SN :: .list .nat :: .list (.list .nat) :: G

/-- the negated coefficients of mb ++ [1] mod p. -/
def ngT (mb : Tm G (.list .nat)) (p : Tm G .nat) : Tm G (.list .nat) := mapMT (scalT mb (predT p)) p

theorem den_ngT (mb : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (q : Nat) (hp : den p r = q + 1) :
    den (ngT mb p) r = mapMd (q + 1) (mulL q (den mb r)) := by
  unfold ngT
  rw [den_mapMT, den_scalT, den_pred, hp]
  exact mapMod_md (q + 1) (Nat.zero_lt_succ q) _

theorem bc (x y : Bool) : bite false y x = cond x false y := by
  cases x with
  | true => rfl
  | false => rfl

def stepN : Tm (GN G) SN :=
  .pair (.ite (allZT (remT (.fst (.snd (.var .z))) (ngT (.var (.s .z)) (.snd (.snd (.var .z)))) (.snd (.snd (.var .z)))
      (lenT (.var (.s .z))))) .ff (.fst (.var .z)))
    (.snd (.var .z))

/-- no candidate divides h ++ (top) -- the test noDivN. -/
def noDivT (h : Tm G (.list .nat)) (M : Tm G (.list (.list .nat))) (p : Tm G .nat) : Tm G .bool :=
  .fst (.listrec M (.pair .tt (.pair h p)) stepN)

theorem nd_run (r : Env G) (q : Nat) (h : List Nat) : forall M : List (List Nat), NE M ->
    lrec ((true, (h, q + 1)) : Ty.D SN) (fun mb tl s => den (G := GN G) stepN
      (.cons (t := SN) s (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) tl r)))) M = (noDivN q h M, (h, q + 1))
  | [], _ => rfl
  | mb :: M, hne => by
    refine (congrArg (fun s : Ty.D SN => den (G := GN G) stepN (.cons (t := SN) s (.cons (t := .list .nat) mb (.cons (t := .list (.list .nat)) M r))))
      (nd_run r q h M hne.2)).trans ?_
    cases mb with
    | nil => exact absurd hne.1 (Nat.lt_irrefl 0)
    | cons g0 g =>
      have hrem := rem_divT (G := GN G) q g0 g (.fst (.snd (.var .z))) (ngT (.var (.s .z)) (.snd (.snd (.var .z))))
        (.snd (.snd (.var .z))) (lenT (.var (.s .z)))
        (.cons (t := SN) ((noDivN q h M, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) (g0 :: g) (.cons (t := .list (.list .nat)) M r)))
        rfl (den_ngT (G := GN G) (.var (.s .z)) (.snd (.snd (.var .z)))
          (.cons (t := SN) ((noDivN q h M, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) (g0 :: g) (.cons (t := .list (.list .nat)) M r))) q rfl)
        (den_len (G := GN G) (.var (.s .z))
          (.cons (t := SN) ((noDivN q h M, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) (g0 :: g) (.cons (t := .list (.list .nat)) M r))))
      have haz := den_allZT (G := GN G) (remT (.fst (.snd (.var .z))) (ngT (.var (.s .z)) (.snd (.snd (.var .z)))) (.snd (.snd (.var .z)))
          (lenT (.var (.s .z))))
        (.cons (t := SN) ((noDivN q h M, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) (g0 :: g) (.cons (t := .list (.list .nat)) M r)))
      have hb : den (G := GN G) (allZT (remT (.fst (.snd (.var .z))) (ngT (.var (.s .z)) (.snd (.snd (.var .z)))) (.snd (.snd (.var .z)))
          (lenT (.var (.s .z)))))
          (.cons (t := SN) ((noDivN q h M, (h, q + 1)) : Ty.D SN) (.cons (t := .list .nat) (g0 :: g) (.cons (t := .list (.list .nat)) M r)))
          = allZN (divN q (g0 :: g) h).2 := haz.trans (congrArg allZN hrem)
      exact congrArg (fun b : Bool => ((b, (h, q + 1)) : Ty.D SN))
        ((congrArg (bite false (noDivN q h M)) hb).trans (bc (allZN (divN q (g0 :: g) h).2) (noDivN q h M)))

/-- **the no-divisor test by a TL term.** -/
theorem den_noDivT (q : Nat) (h : Tm G (.list .nat)) (M : Tm G (.list (.list .nat))) (p : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hne : NE (den M r)) :
    den (noDivT h M p) r = noDivN q (den h r) (den M r) := by
  show (lrec ((true, (den h r, den p r)) : Ty.D SN) _ (den M r)).1 = _
  rw [hp]
  exact congrArg Prod.fst (nd_run r q (den h r) (den M r) hne)

end

end Found.Pnp3126

#print axioms Found.Pnp3126.az_run
#print axioms Found.Pnp3126.den_allZT
#print axioms Found.Pnp3126.den_ngT
#print axioms Found.Pnp3126.bc
#print axioms Found.Pnp3126.nd_run
#print axioms Found.Pnp3126.den_noDivT
