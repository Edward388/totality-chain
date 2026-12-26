/-
  T330 piece 3124. found/Pnp3124 -- chain 3, step C3-7 s4 (TLA9f-14a, route R2): the remainder of a value-list
  polynomial by g ++ [1] as a TL term. Pnp3120 showed that the remainder of divN is the fold remF: start from d zeros,
  and for each coefficient c from the top multiply by x mod (p, g) and add c in place 0 mod p. remT carries (acc, (ng, p))
  in its state like mulPT (Pnp3062); the place-0 addition is a listcase on the multiplied vector with modT (addT c x)
  (addC0B, den_addC0B), and the start is zerosT d (den_zerosT). So remT computes remF (den_remT), hence the remainder
  of divN (rem_divT, by Pnp3120.rem_divN).
    * zerosT, den_zerosT, SR, GR, addC0B, den_addC0B, stepR, remT, rem_run, den_remT, rem_divT.
  CIC dependence: none.
-/
import found.Pnp3120
namespace Found.Pnp3124
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp3053 (modT cnt cnt_md)
open Found.Pnp3055 (den_modC mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3059 (xmulS xmulPT den_xmulPT)
open Found.Pnp3116 (zerosN divN)
open Found.Pnp3120 (addC0 remF rem_divN)
open LibMod (md)

section
variable {G : List Ty}

/-- d zeros. -/
def zerosT (d : Tm G .nat) : Tm G (.list .nat) := .natrec d .nil (.cons .zero (.var .z))

theorem zr_run (q : Nat) : forall d : Nat, nrec ([] : List Nat) (fun _ s => 0 :: s) d = zerosN q d
  | 0 => rfl
  | d + 1 => by
    show 0 :: nrec ([] : List Nat) (fun _ s => 0 :: s) d = md (q + 1) 0 :: zerosN q d
    rw [zr_run q d, LibMod.md_of_lt (LibMod.pos q) (LibMod.pos q)]

theorem den_zerosT (q : Nat) (d : Tm G .nat) (r : Env G) : den (zerosT d) r = zerosN q (den d r) :=
  zr_run q (den d r)

/-- the state (acc, (ng, p)). -/
abbrev SR : Ty := .prod (.list .nat) (.prod (.list .nat) .nat)
abbrev GR (G : List Ty) : List Ty := SR :: .nat :: .list .nat :: G

/-- add the current coefficient c (in place 0) mod p. -/
def addC0B (m : Tm (GR G) (.list .nat)) : Tm (GR G) (.list .nat) :=
  .listcase m .nil (.cons (modT (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.snd (.var (.s (.s .z)))))) (.var (.s .z)))

theorem den_addC0B (m : Tm (GR G) (.list .nat)) (acc ng : List Nat) (p c : Nat) (tl : List Nat) (r : Env G)
    (hp : Nat.lt 0 p) :
    den (addC0B m) (.cons (t := SR) ((acc, (ng, p)) : Ty.D SR) (.cons (t := .nat) c (.cons (t := .list .nat) tl r))) =
      addC0 p c (den m (.cons (t := SR) ((acc, (ng, p)) : Ty.D SR) (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))) := by
  show lcase _ _ (den m (.cons (t := SR) ((acc, (ng, p)) : Ty.D SR) (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))) = _
  generalize den m (.cons (t := SR) ((acc, (ng, p)) : Ty.D SR) (.cons (t := .nat) c (.cons (t := .list .nat) tl r))) = L
  cases L with
  | nil => rfl
  | cons x l =>
    have h1 := den_modC (G := .nat :: .list .nat :: GR G) (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.snd (.var (.s (.s .z)))))
      (.cons (t := .nat) x (.cons (t := .list .nat) l (.cons (t := SR) ((acc, (ng, p)) : Ty.D SR) (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))))
    have h2 := den_add (G := .nat :: .list .nat :: GR G) (.var (.s (.s (.s .z)))) (.var .z)
      (.cons (t := .nat) x (.cons (t := .list .nat) l (.cons (t := SR) ((acc, (ng, p)) : Ty.D SR) (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))))
    exact congrArg (fun y : Nat => y :: l) ((h1.trans (congrArg (cnt p) h2)).trans (cnt_md p hp (Nat.add c x)))

def stepR : Tm (GR G) SR :=
  .pair (addC0B (xmulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z))))) (.snd (.var .z))

/-- the remainder of l by g ++ [1] (ng = negated lower coefficients of g, p, d = deg g). -/
def remT (l ng : Tm G (.list .nat)) (p d : Tm G .nat) : Tm G (.list .nat) :=
  .fst (.listrec l (.pair (zerosT d) (.pair ng p)) stepR)

theorem rem_run (r : Env G) (q p : Nat) (hpq : p = q + 1) (ng : List Nat) (d : Nat) : forall l : List Nat,
    lrec ((zerosN q d, (ng, p)) : Ty.D SR) (fun c tl s => den (G := GR G) stepR
      (.cons (t := SR) s (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))) l = (remF q ng d l, (ng, p))
  | [] => rfl
  | c :: l => by
    have hp : Nat.lt 0 p := by rw [hpq]; exact Nat.zero_lt_succ q
    refine (congrArg (fun s : Ty.D SR => den (G := GR G) stepR (.cons (t := SR) s (.cons (t := .nat) c (.cons (t := .list .nat) l r))))
      (rem_run r q p hpq ng d l)).trans ?_
    have h1 := den_addC0B (G := G) (xmulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z))))
      (remF q ng d l) ng p c l r hp
    have h2 := den_xmulPT (G := GR G) (.fst (.var .z)) (.fst (.snd (.var .z))) (.snd (.snd (.var .z)))
      (Env.cons (t := SR) ((remF q ng d l, (ng, p)) : Ty.D SR) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) l r))) hp
    have h3 : addC0 p c (xmulS p ng (remF q ng d l)) = remF q ng d (c :: l) := by
      rw [hpq]
      rfl
    exact congrArg (fun y : List Nat => ((y, (ng, p)) : Ty.D SR)) ((h1.trans (congrArg (addC0 p c) h2)).trans h3)

/-- **the remainder fold by a TL term.** -/
theorem den_remT (q : Nat) (l ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G) (hp : den p r = q + 1) :
    den (remT l ng p d) r = remF q (den ng r) (den d r) (den l r) := by
  show (lrec ((den (zerosT d) r, (den ng r, den p r)) : Ty.D SR) _ (den l r)).1 = _
  rw [den_zerosT q d r]
  exact congrArg Prod.fst (rem_run r q (den p r) hp (den ng r) (den d r) (den l r))

/-- **the remainder of divN by a TL term.** -/
theorem rem_divT (q g0 : Nat) (g : List Nat) (l : Tm G (.list .nat)) (ng : Tm G (.list .nat)) (p d : Tm G .nat)
    (r : Env G) (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g)))
    (hd : den d r = g.length + 1) :
    den (remT l ng p d) r = (divN q (g0 :: g) (den l r)).2 := by
  rw [den_remT q l ng p d r hp, hng, hd]
  exact (rem_divN q g0 g (den l r)).symm

end

end Found.Pnp3124

#print axioms Found.Pnp3124.zr_run
#print axioms Found.Pnp3124.den_zerosT
#print axioms Found.Pnp3124.den_addC0B
#print axioms Found.Pnp3124.rem_run
#print axioms Found.Pnp3124.den_remT
#print axioms Found.Pnp3124.rem_divT
