/-
  T333 piece Mot26. found/Mot26 -- more vectors than coordinates are linearly dependent (the
  dimension count behind lengths of quotients; definition ladder toward intersection numbers, the
  standard conjectures and motives).

  Vectors are maps Nat -> R vanishing from coordinate n on (SuppL n). lc cs vs is the linear
  combination with coefficients cs. If there are more than n vectors, some combination with a
  nonzero coefficient vanishes at every coordinate (dep). Proof by elimination: if the first vector
  v vanishes, take it with coefficient 1; otherwise pick a coordinate p with v p nonzero (findNZ),
  subtract from every other vector u the multiple (u p / v p) v (el), drop coordinate p (rix) and
  use the case n - 1; the coefficient of v is minus the sum of the multiples used (sa).
    * sel, rix, findNZ, orElse, pick, SuppL, lc, zs, nz;
    * ble_refl, ble_succ_l, ble_trans, ble_succ_self, ble_step, ble_or_eq, beq_eq, beq_refl, rix_supp,
      rix_hit, findNZ_none, findNZ_some, zs_len, lc_zs, map_len, lc_comp, mul_neg_l, lc_el, lc_el_p,
      dep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot25

namespace Found.Mot26

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot13 (neg_zero' mul_neg_r)
open Found.Mot17 (mul_one')

/-! Natural numbers through Nat.ble and Nat.beq. -/

theorem ble_refl : forall n : Nat, Nat.ble n n = true
  | 0 => rfl
  | n + 1 => ble_refl n

theorem ble_succ_l : forall a b : Nat, Nat.ble (a + 1) b = true -> Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => ble_succ_l a b h

theorem ble_trans : forall a b c : Nat, Nat.ble a b = true -> Nat.ble b c = true -> Nat.ble a c = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h, _ => Bool.noConfusion h
  | _ + 1, _ + 1, 0, _, h => Bool.noConfusion h
  | a + 1, b + 1, c + 1, h1, h2 => ble_trans a b c h1 h2

theorem ble_succ_self : forall i : Nat, Nat.ble (i + 1) i = false
  | 0 => rfl
  | i + 1 => ble_succ_self i

/-- a <= p and not a + 1 <= p give a = p. -/
theorem ble_step : forall a p : Nat, Nat.ble a p = true -> Nat.ble (a + 1) p = false -> a = p
  | 0, 0, _, _ => rfl
  | 0, _ + 1, _, h => Bool.noConfusion h
  | _ + 1, 0, h, _ => Bool.noConfusion h
  | a + 1, p + 1, h1, h2 => congrArg Nat.succ (ble_step a p h1 h2)

theorem ble_or_eq : forall i n : Nat, Nat.ble i n = true -> Nat.ble (i + 1) n = true \/ i = n
  | 0, 0, _ => Or.inr rfl
  | 0, _ + 1, _ => Or.inl rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | i + 1, n + 1, h => by
    cases ble_or_eq i n h with
    | inl h' => exact Or.inl h'
    | inr e => exact Or.inr (congrArg Nat.succ e)

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem beq_refl : forall a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_refl a

def sel : Bool -> Nat -> Nat -> Nat
  | true, a, _ => a
  | false, _, b => b

/-- The coordinates other than p, in order. -/
def rix (p i : Nat) : Nat := sel (Nat.blt i p) i (i + 1)

theorem rix_supp (p n i : Nat) (hp : Nat.ble p n = true) (hi : Nat.ble n i = true) : Nat.ble (n + 1) (rix p i) = true := by
  cases hb : Nat.blt i p with
  | true =>
    have h1 : Nat.ble (i + 1) n = true := ble_trans (i + 1) p n hb hp
    have h2 : Nat.ble (i + 1) i = true := ble_trans (i + 1) n i h1 hi
    rw [ble_succ_self] at h2
    exact Bool.noConfusion h2
  | false =>
    show Nat.ble (n + 1) (sel (Nat.blt i p) i (i + 1)) = true
    rw [hb]
    exact hi

theorem rix_hit (p k : Nat) (hk : Nat.beq k p = false) : Exists fun i => rix p i = k := by
  cases hb : Nat.blt k p with
  | true =>
    refine Exists.intro k ?_
    show sel (Nat.blt k p) k (k + 1) = k
    rw [hb]
    rfl
  | false =>
    cases k with
    | zero =>
      cases p with
      | zero => exact Bool.noConfusion hk
      | succ p => exact Bool.noConfusion hb
    | succ j =>
      cases hj : Nat.blt j p with
      | true =>
        have e := ble_step (j + 1) p hj hb
        rw [e, beq_refl] at hk
        exact Bool.noConfusion hk
      | false =>
        refine Exists.intro j ?_
        show sel (Nat.blt j p) j (j + 1) = j + 1
        rw [hj]
        rfl

section
variable {R : Type} (F : Fld R)

def orElse : Option Nat -> Option Nat -> Option Nat
  | some p, _ => some p
  | none, o => o

def pick : Bool -> Nat -> Option Nat
  | true, _ => none
  | false, n => some n

/-- The first coordinate below n where v is not zero. -/
def findNZ (v : Nat -> R) : Nat -> Option Nat
  | 0 => none
  | n + 1 => orElse (findNZ v n) (pick (F.beq (v n) F.zero) n)

theorem findNZ_none (v : Nat -> R) : forall n : Nat, findNZ F v n = none -> forall i, Nat.blt i n = true -> v i = F.zero
  | 0, _, _, h => Bool.noConfusion h
  | n + 1, h, i, hi => by
    cases hf : findNZ F v n with
    | some p =>
      have h' : orElse (findNZ F v n) (pick (F.beq (v n) F.zero) n) = none := h
      rw [hf] at h'
      have h'' : some p = none := h'
      cases h''
    | none =>
      have h' : orElse (findNZ F v n) (pick (F.beq (v n) F.zero) n) = none := h
      rw [hf] at h'
      cases ble_or_eq (i + 1) (n + 1) hi with
      | inl hl => exact findNZ_none v n hf i hl
      | inr e =>
        have e' : i = n := Nat.succ.inj e
        rw [e']
        cases hz : F.beq (v n) F.zero with
        | true => exact F.beq_iff_l _ _ hz
        | false =>
          rw [hz] at h'
          have h'' : some n = none := h'
          cases h''

theorem findNZ_some (v : Nat -> R) : forall n p : Nat, findNZ F v n = some p ->
    Nat.ble p n = true /\ Nat.ble (p + 1) n = true /\ (v p = F.zero -> False)
  | 0, p, h => by
    have h' : (none : Option Nat) = some p := h
    cases h'
  | n + 1, p, h => by
    cases hf : findNZ F v n with
    | some q =>
      have h' : orElse (findNZ F v n) (pick (F.beq (v n) F.zero) n) = some p := h
      rw [hf] at h'
      have h'' : some q = some p := h'
      have e : q = p := by cases h''; rfl
      rw [<- e]
      have ⟨a, b, c⟩ := findNZ_some v n q hf
      exact And.intro (ble_trans q n (n + 1) a (ble_succ_l n (n + 1) (ble_refl (n + 1))))
        (And.intro (ble_trans (q + 1) n (n + 1) b (ble_succ_l n (n + 1) (ble_refl (n + 1)))) c)
    | none =>
      have h' : orElse (findNZ F v n) (pick (F.beq (v n) F.zero) n) = some p := h
      rw [hf] at h'
      cases hz : F.beq (v n) F.zero with
      | true =>
        rw [hz] at h'
        have h'' : (none : Option Nat) = some p := h'
        cases h''
      | false =>
        rw [hz] at h'
        have h'' : some n = some p := h'
        have e : n = p := by cases h''; rfl
        rw [<- e]
        refine And.intro (ble_succ_l n (n + 1) (ble_refl (n + 1))) (And.intro (ble_refl (n + 1)) ?_)
        intro h0
        rw [F.beq_iff_r _ _ h0] at hz
        exact Bool.noConfusion hz

/-- Every vector vanishes from coordinate n on. -/
def SuppL (n : Nat) : List (Nat -> R) -> Prop
  | [] => True
  | v :: vs => (forall i, Nat.ble n i = true -> v i = F.zero) /\ SuppL n vs

/-- The linear combination with coefficients cs, at coordinate i. -/
def lc : List R -> List (Nat -> R) -> Nat -> R
  | [], [], _ => F.zero
  | [], _ :: _, _ => F.zero
  | _ :: _, [], _ => F.zero
  | c :: cs, v :: vs, i => F.add (F.mul c (v i)) (lc cs vs i)

def zs : Nat -> List R
  | 0 => []
  | n + 1 => F.zero :: zs n

/-- Some coefficient is nonzero. -/
def nz : List R -> Prop
  | [] => False
  | c :: cs => (c = F.zero -> False) \/ nz cs

theorem zs_len : forall n : Nat, (zs F n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zs_len n)

theorem lc_zs (k : Nat) : forall vs : List (Nat -> R), lc F (zs F vs.length) vs k = F.zero
  | [] => rfl
  | v :: vs => by
    show F.add (F.mul F.zero (v k)) (lc F (zs F vs.length) vs k) = F.zero
    rw [lc_zs k vs, DetChain.zero_mul' F.toCRing, F.zero_add]

theorem map_len {A B : Type} (f : A -> B) : forall l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (map_len f l)

theorem lc_comp (r : Nat -> Nat) (i : Nat) : forall (ds : List R) (us : List (Nat -> R)),
    lc F ds (us.map (fun u j => u (r j))) i = lc F ds us (r i)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: ds, u :: us => by
    show F.add (F.mul d (u (r i))) (lc F ds (us.map (fun u j => u (r j))) i) = F.add (F.mul d (u (r i))) (lc F ds us (r i))
    rw [lc_comp r i ds us]

theorem mul_neg_l (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := DetChain.neg_mul_left F.toCRing a b

/-- The multiple of v subtracted from u. -/
def am (v : Nat -> R) (p : Nat) (u : Nat -> R) : R := F.mul (u p) (F.inv (v p))

def el (v : Nat -> R) (p : Nat) (u : Nat -> R) : Nat -> R := fun i => F.add (u i) (F.neg (F.mul (am F v p u) (v i)))

/-- The sum of the multiples, weighted by ds. -/
def sa (v : Nat -> R) (p : Nat) : List R -> List (Nat -> R) -> R
  | [], [] => F.zero
  | [], _ :: _ => F.zero
  | _ :: _, [] => F.zero
  | d :: ds, u :: us => F.add (F.mul d (am F v p u)) (sa v p ds us)

theorem z_eq (x : R) : F.zero = F.add F.zero (F.neg (F.mul F.zero x)) := by
  rw [DetChain.zero_mul' F.toCRing, neg_zero' F.toCRing, F.zero_add]

theorem lc_el (v : Nat -> R) (p k : Nat) : forall (ds : List R) (us : List (Nat -> R)),
    lc F ds (us.map (el F v p)) k = F.add (lc F ds us k) (F.neg (F.mul (sa F v p ds us) (v k)))
  | [], [] => z_eq F (v k)
  | [], _ :: _ => z_eq F (v k)
  | _ :: _, [] => z_eq F (v k)
  | d :: ds, u :: us => by
    show F.add (F.mul d (F.add (u k) (F.neg (F.mul (am F v p u) (v k))))) (lc F ds (us.map (el F v p)) k) =
      F.add (F.add (F.mul d (u k)) (lc F ds us k)) (F.neg (F.mul (F.add (F.mul d (am F v p u)) (sa F v p ds us)) (v k)))
    rw [lc_el v p k ds us, F.distrib, mul_neg_r F.toCRing, DetChain.add_mid4 F.toCRing, DetChain.right_distrib F.toCRing,
      <- Found.Mot10.neg_add' F.toCRing, F.mul_assoc]

theorem lc_el_p (v : Nat -> R) (p : Nat) (hv : v p = F.zero -> False) : forall (ds : List R) (us : List (Nat -> R)),
    lc F ds (us.map (el F v p)) p = F.zero
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | d :: ds, u :: us => by
    show F.add (F.mul d (F.add (u p) (F.neg (F.mul (F.mul (u p) (F.inv (v p))) (v p))))) (lc F ds (us.map (el F v p)) p) = F.zero
    rw [lc_el_p v p hv ds us, F.mul_assoc, F.mul_comm (F.inv (v p)), F.mul_inv (v p) hv, mul_one' F.toCRing, F.add_neg,
      DetChain.mul_zero F.toCRing, F.zero_add]

theorem not_ble : forall n i : Nat, Nat.ble n i = false -> Nat.ble (i + 1) n = true
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, h => not_ble n i h

theorem supp_W (v : Nat -> R) (p n : Nat) (hp : Nat.ble p n = true)
    (hv : forall i, Nat.ble (n + 1) i = true -> v i = F.zero) :
    forall us : List (Nat -> R), SuppL F (n + 1) us -> SuppL F n ((us.map (el F v p)).map (fun u j => u (rix p j)))
  | [], _ => True.intro
  | u :: us, hs => by
    refine And.intro (fun i hi => ?_) (supp_W v p n hp hv us hs.2)
    have hm := rix_supp p n i hp hi
    show F.add (u (rix p i)) (F.neg (F.mul (am F v p u) (v (rix p i)))) = F.zero
    rw [hs.1 _ hm, hv _ hm, DetChain.mul_zero F.toCRing, neg_zero' F.toCRing, F.zero_add]

theorem head_zero (n : Nat) (v : Nat -> R) (vs : List (Nat -> R))
    (hs : forall i, Nat.ble n i = true -> v i = F.zero) (hf : findNZ F v n = none) :
    Exists fun cs : List R => cs.length = (v :: vs).length /\ nz F cs /\ forall i, lc F cs (v :: vs) i = F.zero := by
  refine Exists.intro (F.one :: zs F vs.length)
    (And.intro (congrArg Nat.succ (zs_len F vs.length)) (And.intro (Or.inl F.one_ne_zero) (fun i => ?_)))
  have hv : v i = F.zero := by
    cases hb : Nat.ble n i with
    | true => exact hs i hb
    | false => exact findNZ_none F v n hf i (not_ble n i hb)
  show F.add (F.mul F.one (v i)) (lc F (zs F vs.length) vs i) = F.zero
  rw [hv, lc_zs, F.one_mul, F.zero_add]

/-- More than n vectors in coordinates below n are linearly dependent. -/
theorem dep : forall (n : Nat) (vs : List (Nat -> R)), SuppL F n vs -> Nat.blt n vs.length = true ->
    Exists fun cs : List R => cs.length = vs.length /\ nz F cs /\ forall i, lc F cs vs i = F.zero
  | _, [], _, h => Bool.noConfusion h
  | 0, v :: vs, hs, _ => head_zero F 0 v vs hs.1 rfl
  | n + 1, v :: vs, hs, hl => by
    cases hf : findNZ F v (n + 1) with
    | none => exact head_zero F (n + 1) v vs hs.1 hf
    | some p =>
      have ⟨_, hp2, hv⟩ := findNZ_some F v (n + 1) p hf
      have hpn : Nat.ble p n = true := hp2
      have hlen : Nat.blt n ((vs.map (el F v p)).map (fun u j => u (rix p j))).length = true := by
        rw [map_len, map_len]
        exact hl
      have ⟨ds, hdl, hnz, hz⟩ := dep n _ (supp_W F v p n hpn hs.1 vs hs.2) hlen
      have hall : forall k, lc F ds (vs.map (el F v p)) k = F.zero := by
        intro k
        cases hk : Nat.beq k p with
        | true =>
          rw [beq_eq k p hk]
          exact lc_el_p F v p hv ds vs
        | false =>
          have ⟨i, e⟩ := rix_hit p k hk
          rw [<- e, <- lc_comp F (rix p) i ds (vs.map (el F v p))]
          exact hz i
      refine Exists.intro (F.neg (sa F v p ds vs) :: ds) (And.intro ?_ (And.intro (Or.inr hnz) (fun k => ?_)))
      · rw [map_len, map_len] at hdl
        exact congrArg Nat.succ hdl
      · have e := hall k
        rw [lc_el] at e
        have e' := Found.Mot12.sub_zero_eq F _ _ e
        show F.add (F.mul (F.neg (sa F v p ds vs)) (v k)) (lc F ds vs k) = F.zero
        rw [e', mul_neg_l, DetChain.add_neg' F.toCRing]

end

end Found.Mot26

#print axioms Found.Mot26.ble_refl
#print axioms Found.Mot26.ble_succ_l
#print axioms Found.Mot26.ble_trans
#print axioms Found.Mot26.ble_succ_self
#print axioms Found.Mot26.ble_step
#print axioms Found.Mot26.ble_or_eq
#print axioms Found.Mot26.beq_eq
#print axioms Found.Mot26.beq_refl
#print axioms Found.Mot26.rix_supp
#print axioms Found.Mot26.rix_hit
#print axioms Found.Mot26.findNZ_none
#print axioms Found.Mot26.findNZ_some
#print axioms Found.Mot26.zs_len
#print axioms Found.Mot26.lc_zs
#print axioms Found.Mot26.map_len
#print axioms Found.Mot26.lc_comp
#print axioms Found.Mot26.mul_neg_l
#print axioms Found.Mot26.z_eq
#print axioms Found.Mot26.lc_el
#print axioms Found.Mot26.lc_el_p
#print axioms Found.Mot26.not_ble
#print axioms Found.Mot26.supp_W
#print axioms Found.Mot26.head_zero
#print axioms Found.Mot26.dep
