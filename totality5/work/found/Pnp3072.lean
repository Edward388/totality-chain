/-
  T330 piece 3072. found/Pnp3072 -- chain 3, step C3-7 s4 (TLA9f-10, route R2): the list of all coefficient vectors of
  length d with entries below p, as a TL term. allVT runs a natrec over d whose state is (list so far, p); each step
  prepends every c < p (rangeS) to every vector of the list so far (blk, consAll, appS), all written as nested
  listrecs inside the step, so den_allVT holds by computation. A vector is in allV p d exactly when it has length d and
  all entries below p (mem_allV). These are the candidate coefficient vectors for the seed polynomial.
    * appS, consAll, blk, rangeS, allV, den_allVT, mem_appS, mem_consAll, mem_range, mem_blk, allV_succ, Good, mem_allV.
  CIC dependence: none.
-/
import found.Pnp2968
namespace Found.Pnp3072
set_option autoImplicit false
open Found.Pnp2968

def appS (a b : List (List Nat)) : List (List Nat) := lrec b (fun x _ acc => x :: acc) a
def consAll (c : Nat) (l : List (List Nat)) : List (List Nat) := lrec [] (fun v _ acc => (c :: v) :: acc) l
def blk (acc : List (List Nat)) (cs : List Nat) : List (List Nat) := lrec [] (fun c _ res => appS (consAll c acc) res) cs
def rangeS (p : Nat) : List Nat := nrec [] (fun k acc => k :: acc) p
def allVS (p : Nat) (d : Nat) : List (List Nat) × Nat :=
  nrec ([[]], p) (fun _ s => (blk s.1 (rangeS s.2), s.2)) d
def allV (p d : Nat) : List (List Nat) := (allVS p d).1

section
variable {G : List Ty}

abbrev SV : Ty := .prod (.list (.list .nat)) .nat
abbrev OV (G : List Ty) : List Ty := SV :: .nat :: G
abbrev IV (G : List Ty) : List Ty := .list (.list .nat) :: .nat :: .list .nat :: OV G

def rangeT {G : List Ty} (p : Tm G .nat) : Tm G (.list .nat) := .natrec p .nil (.cons (.var (.s .z)) (.var .z))
def consAllT : Tm (IV G) (.list (.list .nat)) :=
  .listrec (.fst (.var (.s (.s (.s .z))))) .nil (.cons (.cons (.var (.s (.s (.s (.s .z))))) (.var (.s .z))) (.var .z))
def appIT : Tm (IV G) (.list (.list .nat)) := .listrec (consAllT (G := G)) (.var .z) (.cons (.var (.s .z)) (.var .z))
def stepV : Tm (OV G) SV := .pair (.listrec (rangeT (.snd (.var .z))) .nil (appIT (G := G))) (.snd (.var .z))
def allVT (d p : Tm G .nat) : Tm G (.list (.list .nat)) := .fst (.natrec d (.pair (.cons .nil .nil) p) stepV)

/-- **the TL term computes allV.** -/
theorem den_allVT (d p : Tm G .nat) (r : Env G) : den (allVT d p) r = allV (den p r) (den d r) := rfl

end

theorem mem_appS_l {x : List Nat} {b : List (List Nat)} : forall {a : List (List Nat)}, List.Mem x a -> List.Mem x (appS a b)
  | _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_appS_l h)

theorem mem_appS_r {x : List Nat} {b : List (List Nat)} : forall (a : List (List Nat)), List.Mem x b -> List.Mem x (appS a b)
  | [], h => h
  | _ :: a, h => List.Mem.tail _ (mem_appS_r a h)

theorem mem_appS_inv {x : List Nat} {b : List (List Nat)} : forall (a : List (List Nat)),
    List.Mem x (appS a b) -> List.Mem x a \/ List.Mem x b
  | [], h => Or.inr h
  | y :: a, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_appS_inv a h' with
      | inl q => exact Or.inl (List.Mem.tail _ q)
      | inr q => exact Or.inr q

theorem mem_consAll (c : Nat) (w : List Nat) : forall (l : List (List Nat)),
    List.Mem w (consAll c l) -> Exists (fun v => List.Mem v l /\ w = c :: v)
  | [], h => nomatch h
  | v :: l, h => by
    cases h with
    | head => exact Exists.intro v (And.intro (List.Mem.head _) rfl)
    | tail _ h' =>
      cases mem_consAll c w l h' with
      | intro u hu => exact Exists.intro u (And.intro (List.Mem.tail _ hu.1) hu.2)

theorem consAll_mem (c : Nat) (v : List Nat) : forall (l : List (List Nat)), List.Mem v l -> List.Mem (c :: v) (consAll c l)
  | _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (consAll_mem c v _ h)

theorem lt_succ_cases {k : Nat} : forall {p : Nat}, k < p + 1 -> k = p \/ k < p
  | 0, h => match k, h with
    | 0, _ => Or.inl rfl
    | _ + 1, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | p + 1, h => match k, h with
    | 0, _ => Or.inr (Nat.succ_pos p)
    | _ + 1, h => match lt_succ_cases (p := p) (Nat.le_of_succ_le_succ h) with
      | Or.inl e => Or.inl (congrArg Nat.succ e)
      | Or.inr l => Or.inr (Nat.succ_lt_succ l)

theorem mem_range : forall (p k : Nat), List.Mem k (rangeS p) -> k < p
  | 0, _, h => nomatch h
  | p + 1, k, h => by
    cases h with
    | head => exact Nat.lt_succ_self p
    | tail _ h' => exact Nat.lt_trans (mem_range p k h') (Nat.lt_succ_self p)

theorem range_mem : forall (p k : Nat), k < p -> List.Mem k (rangeS p)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | p + 1, k, h => match lt_succ_cases h with
    | Or.inl e => by rw [e]; exact List.Mem.head _
    | Or.inr l => List.Mem.tail _ (range_mem p k l)

theorem mem_blk (acc : List (List Nat)) (w : List Nat) : forall (cs : List Nat),
    List.Mem w (blk acc cs) -> Exists (fun c => List.Mem c cs /\ Exists (fun v => List.Mem v acc /\ w = c :: v))
  | [], h => nomatch h
  | c :: cs, h => by
    cases mem_appS_inv (b := blk acc cs) (consAll c acc) h with
    | inl q =>
      cases mem_consAll c w acc q with
      | intro v hv => exact Exists.intro c (And.intro (List.Mem.head _) (Exists.intro v hv))
    | inr q =>
      cases mem_blk acc w cs q with
      | intro c' hc => exact Exists.intro c' (And.intro (List.Mem.tail _ hc.1) hc.2)

theorem blk_mem (acc : List (List Nat)) (c : Nat) (v : List Nat) (hv : List.Mem v acc) : forall (cs : List Nat),
    List.Mem c cs -> List.Mem (c :: v) (blk acc cs)
  | _, List.Mem.head cs => mem_appS_l (consAll_mem c v acc hv)
  | c' :: cs, List.Mem.tail _ h => mem_appS_r (consAll c' acc) (blk_mem acc c v hv cs h)

theorem allVS_snd (p : Nat) : forall d : Nat, (allVS p d).2 = p
  | 0 => rfl
  | d + 1 => allVS_snd p d

theorem allV_succ (p d : Nat) : allV p (d + 1) = blk (allV p d) (rangeS p) := by
  show blk (allVS p d).1 (rangeS (allVS p d).2) = _
  rw [allVS_snd]
  rfl

/-- length d and all entries below p. -/
def Good (p : Nat) : Nat -> List Nat -> Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | d + 1, c :: v => c < p /\ Good p d v

/-- **the vectors in allV p d are exactly the good ones.** -/
theorem mem_allV (p : Nat) : forall (d : Nat) (v : List Nat), List.Mem v (allV p d) <-> Good p d v
  | 0, [] => Iff.intro (fun _ => True.intro) (fun _ => List.Mem.head _)
  | 0, _ :: _ => Iff.intro (fun h => match h with | List.Mem.tail _ h' => nomatch h') (fun h => nomatch h)
  | d + 1, [] => Iff.intro
      (fun h => by
        rw [allV_succ] at h
        cases mem_blk (allV p d) [] (rangeS p) h with
        | intro c hc => cases hc.2 with
          | intro v hv => exact nomatch hv.2)
      (fun h => nomatch h)
  | d + 1, c :: v => Iff.intro
      (fun h => by
        rw [allV_succ] at h
        cases mem_blk (allV p d) (c :: v) (rangeS p) h with
        | intro c' hc => cases hc.2 with
          | intro v' hv =>
            have e1 : c = c' := (List.cons.inj hv.2).1
            have e2 : v = v' := (List.cons.inj hv.2).2
            rw [e1, e2]
            exact And.intro (mem_range p c' hc.1) ((mem_allV p d v').mp hv.1))
      (fun h => by
        rw [allV_succ]
        exact blk_mem (allV p d) c v ((mem_allV p d v).mpr h.2) (rangeS p) (range_mem p c h.1))

end Found.Pnp3072

#print axioms Found.Pnp3072.den_allVT
#print axioms Found.Pnp3072.mem_appS_l
#print axioms Found.Pnp3072.mem_appS_r
#print axioms Found.Pnp3072.mem_appS_inv
#print axioms Found.Pnp3072.mem_consAll
#print axioms Found.Pnp3072.consAll_mem
#print axioms Found.Pnp3072.lt_succ_cases
#print axioms Found.Pnp3072.mem_range
#print axioms Found.Pnp3072.range_mem
#print axioms Found.Pnp3072.mem_blk
#print axioms Found.Pnp3072.blk_mem
#print axioms Found.Pnp3072.allVS_snd
#print axioms Found.Pnp3072.allV_succ
#print axioms Found.Pnp3072.mem_allV
