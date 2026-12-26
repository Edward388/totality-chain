/-
  T330 piece 3128. found/Pnp3128 -- chain 3, step C3-7 s4 (TLA9f-14c, route R2): the whole value-list irreducibility
  test irrBN (Pnp3118) as one TL term. preT, vcatT and vecsT build window 4's candidate list vecs E n (AccQElems) by
  list and number recursion carrying their fixed arguments in the state (den_preT, den_vcatT, den_vecsT; KumUnits.app
  is ++, app_eq). Every vector of vecs E (d+1) has length d+1 (len_vecs), so the list is nonempty-entried (NE) and the
  no-divisor test of Pnp3126 applies; upToT runs d from 0 (den_upToT = upToN). irrBT appends the top coefficient
  md p 1 and calls upToT with n = pred |h| (den_irrBT = irrBN; for h = [] both are true).
    * app_eq, preT, vcatT, vecsT and their den theorems, AllL, len_vecs, ne_vecs, upToT, den_upToT, irrBT, den_irrBT.
  CIC dependence: none.
-/
import found.Pnp3126
namespace Found.Pnp3128
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (predT den_pred)
open Found.Pnp2989 (appT den_app lenT den_len)
open Found.Pnp3053 (modT cnt cnt_md)
open Found.Pnp3055 (den_modC)
open Found.Pnp3118 (noDivN upToN irrBN)
open Found.Pnp3126 (NE noDivT den_noDivT)
open LibAccQElems (pre vcat vecs)
open LibMod (md)

theorem app_eq {A : Type} : forall a b : List A, LibKumUnits.app a b = List.append a b
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons x) (app_eq a b)

section
variable {G : List Ty}

abbrev LN : Ty := .list .nat
abbrev LLN : Ty := .list (.list .nat)

/-- c :: v for every v of V. -/
def preT (c : Tm G .nat) (V : Tm G LLN) : Tm G LLN :=
  .fst (.listrec V (.pair .nil c) (.pair (.cons (.cons (.snd (.var .z)) (.var (.s .z))) (.fst (.var .z))) (.snd (.var .z))))

theorem pre_run (r : Env G) (c : Nat) : forall V : List (List Nat),
    lrec ((([] : List (List Nat)), c) : Ty.D (.prod LLN .nat)) (fun v tl s => den (G := Ty.prod LLN .nat :: LN :: LLN :: G)
      (.pair (.cons (.cons (.snd (.var .z)) (.var (.s .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod LLN .nat) s (.cons (t := LN) v (.cons (t := LLN) tl r)))) V = (pre c V, c)
  | [] => rfl
  | v :: V =>
    (congrArg (fun s : Ty.D (.prod LLN .nat) => den (G := Ty.prod LLN .nat :: LN :: LLN :: G)
      (.pair (.cons (.cons (.snd (.var .z)) (.var (.s .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod LLN .nat) s (.cons (t := LN) v (.cons (t := LLN) V r)))) (pre_run r c V)).trans rfl

theorem den_preT (c : Tm G .nat) (V : Tm G LLN) (r : Env G) : den (preT c V) r = pre (den c r) (den V r) :=
  congrArg Prod.fst (pre_run r (den c r) (den V r))

/-- c :: v for every c of E and v of V. -/
def vcatT (V : Tm G LLN) (E : Tm G LN) : Tm G LLN :=
  .fst (.listrec E (.pair .nil V) (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))))

theorem vcat_run (r : Env G) (V : List (List Nat)) : forall E : List Nat,
    lrec ((([] : List (List Nat)), V) : Ty.D (.prod LLN LLN)) (fun c tl s => den (G := Ty.prod LLN LLN :: .nat :: LN :: G)
      (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod LLN LLN) s (.cons (t := .nat) c (.cons (t := LN) tl r)))) E = (vcat V E, V)
  | [] => rfl
  | c :: E => by
    have ih := vcat_run r V E
    have h1 := den_app (G := Ty.prod LLN LLN :: .nat :: LN :: G) (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))
      (.cons (t := .prod LLN LLN) ((vcat V E, V) : Ty.D (.prod LLN LLN)) (.cons (t := .nat) c (.cons (t := LN) E r)))
    have h2 := den_preT (G := Ty.prod LLN LLN :: .nat :: LN :: G) (.var (.s .z)) (.snd (.var .z))
      (.cons (t := .prod LLN LLN) ((vcat V E, V) : Ty.D (.prod LLN LLN)) (.cons (t := .nat) c (.cons (t := LN) E r)))
    refine (congrArg (fun s : Ty.D (.prod LLN LLN) => den (G := Ty.prod LLN LLN :: .nat :: LN :: G)
      (.pair (appT (preT (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod LLN LLN) s (.cons (t := .nat) c (.cons (t := LN) E r)))) ih).trans ?_
    exact congrArg (fun x : List (List Nat) => ((x, V) : Ty.D (.prod LLN LLN)))
      ((h1.trans (congrArg (fun x => List.append x (vcat V E)) h2)).trans (app_eq (pre c V) (vcat V E)).symm)

theorem den_vcatT (V : Tm G LLN) (E : Tm G LN) (r : Env G) : den (vcatT V E) r = vcat (den V r) (den E r) :=
  congrArg Prod.fst (vcat_run r (den V r) (den E r))

/-- the vectors of length n with entries in E. -/
def vecsT (E : Tm G LN) (n : Tm G .nat) : Tm G LLN :=
  .fst (.natrec n (.pair (.cons .nil .nil) E) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))))

theorem vecs_run (r : Env G) (E : List Nat) : forall n : Nat,
    nrec (([[]], E) : Ty.D (.prod LLN LN)) (fun i s => den (G := Ty.prod LLN LN :: .nat :: G)
      (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod LLN LN) s (.cons (t := .nat) i r))) n = (vecs E n, E)
  | 0 => rfl
  | n + 1 => by
    refine (congrArg (fun s : Ty.D (.prod LLN LN) => den (G := Ty.prod LLN LN :: .nat :: G)
      (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z)))
      (.cons (t := .prod LLN LN) s (.cons (t := .nat) n r))) (vecs_run r E n)).trans ?_
    exact congrArg (fun x : List (List Nat) => ((x, E) : Ty.D (.prod LLN LN)))
      (den_vcatT (G := Ty.prod LLN LN :: .nat :: G) (.fst (.var .z)) (.snd (.var .z))
        (.cons (t := .prod LLN LN) ((vecs E n, E) : Ty.D (.prod LLN LN)) (.cons (t := .nat) n r)))

theorem den_vecsT (E : Tm G LN) (n : Tm G .nat) (r : Env G) : den (vecsT E n) r = vecs (den E r) (den n r) :=
  congrArg Prod.fst (vecs_run r (den E r) (den n r))

end

/-- every vector has length n. -/
def AllL (n : Nat) : List (List Nat) -> Prop
  | [] => True
  | v :: V => v.length = n /\ AllL n V

theorem all_pre (c : Nat) (n : Nat) : forall V : List (List Nat), AllL n V -> AllL (n + 1) (pre c V)
  | [], _ => True.intro
  | _ :: V, h => ⟨congrArg Nat.succ h.1, all_pre c n V h.2⟩

theorem all_app (n : Nat) : forall A B : List (List Nat), AllL n A -> AllL n B -> AllL n (LibKumUnits.app A B)
  | [], _, _, hB => hB
  | _ :: A, B, hA, hB => ⟨hA.1, all_app n A B hA.2 hB⟩

theorem all_vcat (n : Nat) (V : List (List Nat)) (hV : AllL n V) : forall E : List Nat, AllL (n + 1) (vcat V E)
  | [] => True.intro
  | c :: E => all_app (n + 1) _ _ (all_pre c n V hV) (all_vcat n V hV E)

theorem len_vecs (E : List Nat) : forall n : Nat, AllL n (vecs E n)
  | 0 => ⟨rfl, True.intro⟩
  | n + 1 => all_vcat n (vecs E n) (len_vecs E n) E

theorem ne_all (n : Nat) : forall V : List (List Nat), AllL (n + 1) V -> NE V
  | [], _ => True.intro
  | _ :: V, h => ⟨by rw [h.1]; exact Nat.zero_lt_succ n, ne_all n V h.2⟩

theorem ne_vecs (E : List Nat) (d : Nat) : NE (vecs E (d + 1)) := ne_all d _ (len_vecs E (d + 1))

section
variable {G : List Ty}

/-- the state (ok, (E, (g, p))). -/
abbrev SU : Ty := .prod .bool (.prod LN (.prod LN .nat))

def stepU : Tm (SU :: .nat :: G) SU :=
  .pair (.ite (noDivT (.fst (.snd (.snd (.var .z)))) (vecsT (.fst (.snd (.var .z))) (.succ (.var (.s .z))))
      (.snd (.snd (.snd (.var .z))))) (.fst (.var .z)) .ff)
    (.snd (.var .z))

/-- upToN as a TL term. -/
def upToT (E g : Tm G LN) (p n : Tm G .nat) : Tm G .bool := .fst (.natrec n (.pair .tt (.pair E (.pair g p))) stepU)

theorem bc2 (x y : Bool) : bite y false x = cond x y false := by
  cases x with
  | true => rfl
  | false => rfl

theorem up_run (r : Env G) (q : Nat) (E g : List Nat) : forall n : Nat,
    nrec ((true, (E, (g, q + 1))) : Ty.D SU) (fun i s => den (G := SU :: .nat :: G) stepU
      (.cons (t := SU) s (.cons (t := .nat) i r))) n = (upToN q E g n, (E, (g, q + 1)))
  | 0 => rfl
  | d + 1 => by
    refine (congrArg (fun s : Ty.D SU => den (G := SU :: .nat :: G) stepU (.cons (t := SU) s (.cons (t := .nat) d r)))
      (up_run r q E g d)).trans ?_
    have hv := den_vecsT (G := SU :: .nat :: G) (.fst (.snd (.var .z))) (.succ (.var (.s .z)))
      (.cons (t := SU) ((upToN q E g d, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) d r))
    have hn := den_noDivT (G := SU :: .nat :: G) q (.fst (.snd (.snd (.var .z)))) (vecsT (.fst (.snd (.var .z))) (.succ (.var (.s .z))))
      (.snd (.snd (.snd (.var .z))))
      (.cons (t := SU) ((upToN q E g d, (E, (g, q + 1))) : Ty.D SU) (.cons (t := .nat) d r)) rfl
      (by rw [hv]; exact ne_vecs E d)
    have hb := hn.trans (congrArg (noDivN q g) hv)
    exact congrArg (fun b : Bool => ((b, (E, (g, q + 1))) : Ty.D SU))
      ((congrArg (fun x => bite (upToN q E g d) false x) hb).trans (bc2 _ _))

theorem den_upToT (q : Nat) (E g : Tm G LN) (p n : Tm G .nat) (r : Env G) (hp : den p r = q + 1) :
    den (upToT E g p n) r = upToN q (den E r) (den g r) (den n r) := by
  show (nrec ((true, (den E r, (den g r, den p r))) : Ty.D SU) _ (den n r)).1 = _
  rw [hp]
  exact congrArg Prod.fst (up_run r q (den E r) (den g r) (den n r))

/-- the irreducibility test irrBN as a TL term. -/
def irrBT (E h : Tm G LN) (p : Tm G .nat) : Tm G .bool :=
  upToT E (appT h (.cons (modT (.succ .zero) p) .nil)) p (predT (lenT h))

theorem den_irrBT (q : Nat) (E h : Tm G LN) (p : Tm G .nat) (r : Env G) (hp : den p r = q + 1) :
    den (irrBT E h p) r = irrBN q (den E r) (den h r) := by
  have hm : den (modT (.succ .zero) p) r = md (q + 1) 1 :=
    (den_modC (.succ .zero) p r).trans (by rw [hp]; exact cnt_md (q + 1) (Nat.zero_lt_succ q) 1)
  unfold irrBT
  rw [den_upToT q E _ p _ r hp, den_app, den_pred, den_len]
  have hl : den (G := G) (.cons (modT (.succ .zero) p) .nil) r = [md (q + 1) 1] := congrArg (fun x => [x]) hm
  rw [hl]
  generalize den h r = H
  cases H with
  | nil => rfl
  | cons a l => rfl

end

end Found.Pnp3128

#print axioms Found.Pnp3128.app_eq
#print axioms Found.Pnp3128.pre_run
#print axioms Found.Pnp3128.den_preT
#print axioms Found.Pnp3128.vcat_run
#print axioms Found.Pnp3128.den_vcatT
#print axioms Found.Pnp3128.vecs_run
#print axioms Found.Pnp3128.den_vecsT
#print axioms Found.Pnp3128.all_pre
#print axioms Found.Pnp3128.all_app
#print axioms Found.Pnp3128.all_vcat
#print axioms Found.Pnp3128.len_vecs
#print axioms Found.Pnp3128.ne_all
#print axioms Found.Pnp3128.ne_vecs
#print axioms Found.Pnp3128.bc2
#print axioms Found.Pnp3128.up_run
#print axioms Found.Pnp3128.den_upToT
#print axioms Found.Pnp3128.den_irrBT
