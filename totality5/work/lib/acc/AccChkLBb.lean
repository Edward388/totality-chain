/-
  lib/acc/AccChkLBb.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the advice-bit checker on plain
  data (requested by window 5, 2026-12-19 23:08 PST, item (b)). Field elements are their indices in F.els (Nat), the
  operations are lookups lk in the tables ta = tabL (addI F) N and tm = tabL (mulI F) N (AccFieldTable), with
  i0 = enc F 0 and i1 = enc F 1. evI is Horner evaluation on indices (evI_eq: it is the index of the field value);
  walk is the block walk over indices 0, …, N−1 (goG_walk relates it to goG over F.els); bitGb and chkLBb are bitG and
  chkLB on this data, equal to them for the tables of F (bitGb_eq, chkLBb_eq), so the checker is a function of Nat
  lists, Bool lists and the formula G only.
    lk, evI, cfI, cfIL, decL, walk, walk_shift, walk_congr, walk_lt, walk_ge, goG_lt, goG_ge, goG_walk, evI_eq, decL_cfIL, cfIL_lt, bitGb, bitGb_eq,
    chkLBb, chkLBb_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScanFeas

namespace LibAccChkLBb
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccHadAgree LibAccEwParity
open LibAccJohnson1 LibAccAdvice LibAccLChk LibAccLBitAdv LibAccBitG LibAccEncGBit LibAccEncG
open LibAccFieldTable LibKumTower DetChain LibRing LibPoly

def lk (T : List (List Nat)) (a b : Nat) : Nat := getL 0 (getL [] T a) b

def evI (ta tm : List (List Nat)) (i0 x : Nat) : List Nat → Nat
  | [] => i0
  | c :: p => lk ta c (lk tm x (evI ta tm i0 x p))

def cfI (i0 i1 : Nat) (b : Bool) : Nat := match b with
  | true => i1
  | false => i0

def cfIL (i0 i1 : Nat) : List Bool → List Nat
  | [] => []
  | b :: z => cfI i0 i1 b :: cfIL i0 i1 z

/-- The block walk over indices s, …, s+c−1 with block length B and block function v. -/
def walk (B : Nat) (v : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | _, 0, _ => false
  | s, c + 1, i => match Nat.decLt i B with
    | isTrue _ => v s i
    | isFalse _ => walk B v (s + 1) c (i - B)

theorem walk_shift (B : Nat) (v : Nat → Nat → Bool) : ∀ (c s i : Nat),
    walk B v (s + 1) c i = walk B (fun r => v (r + 1)) s c i
  | 0, _, _ => rfl
  | c + 1, s, i => by
    show (match Nat.decLt i B with
      | isTrue _ => v (s + 1) i
      | isFalse _ => walk B v (s + 1 + 1) c (i - B)) =
      (match Nat.decLt i B with
      | isTrue _ => v (s + 1) i
      | isFalse _ => walk B (fun r => v (r + 1)) (s + 1) c (i - B))
    cases Nat.decLt i B with
    | isTrue _ => rfl
    | isFalse _ => exact walk_shift B v c (s + 1) (i - B)

theorem walk_congr (B : Nat) (v v' : Nat → Nat → Bool) : ∀ (c s : Nat), (∀ r, r < s + c → ∀ i, v r i = v' r i) →
    ∀ i, walk B v s c i = walk B v' s c i
  | 0, _, _, _ => rfl
  | c + 1, s, h, i => by
    have e : s + 1 + c = s + (c + 1) := by lib_nat
    show (match Nat.decLt i B with
      | isTrue _ => v s i
      | isFalse _ => walk B v (s + 1) c (i - B)) =
      (match Nat.decLt i B with
      | isTrue _ => v' s i
      | isFalse _ => walk B v' (s + 1) c (i - B))
    cases Nat.decLt i B with
    | isTrue _ => exact h s (Nat.lt_add_of_pos_right (Nat.succ_pos c)) i
    | isFalse _ => exact walk_congr B v v' c (s + 1) (fun r hr => h r (e ▸ hr)) (i - B)

section
variable {R : Type} (F : FFData R)

def decL : List Nat → List R
  | [] => []
  | c :: p => dec F c :: decL p

theorem walk_lt (B : Nat) (v : Nat → Nat → Bool) (s c i : Nat) (h : i < B) : walk B v s (c + 1) i = v s i := by
  show (match Nat.decLt i B with
    | isTrue _ => v s i
    | isFalse _ => walk B v (s + 1) c (i - B)) = v s i
  cases Nat.decLt i B with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem walk_ge (B : Nat) (v : Nat → Nat → Bool) (s c i : Nat) (h : ¬ i < B) :
    walk B v s (c + 1) i = walk B v (s + 1) c (i - B) := by
  show (match Nat.decLt i B with
    | isTrue _ => v s i
    | isFalse _ => walk B v (s + 1) c (i - B)) = _
  cases Nat.decLt i B with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem goG_lt (t : Nat) (p : List R) (x : R) (xs : List R) (i : Nat) (h : i < 2 ^ (t + 1)) :
    goG F t p (x :: xs) i = dotB (getW (cube (t + 1)) i) (symb F (t + 1) p x) := by
  show (match Nat.decLt i (2 ^ (t + 1)) with
    | isTrue _ => dotB (getW (cube (t + 1)) i) (symb F (t + 1) p x)
    | isFalse _ => goG F t p xs (i - 2 ^ (t + 1))) = _
  cases Nat.decLt i (2 ^ (t + 1)) with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem goG_ge (t : Nat) (p : List R) (x : R) (xs : List R) (i : Nat) (h : ¬ i < 2 ^ (t + 1)) :
    goG F t p (x :: xs) i = goG F t p xs (i - 2 ^ (t + 1)) := by
  show (match Nat.decLt i (2 ^ (t + 1)) with
    | isTrue _ => dotB (getW (cube (t + 1)) i) (symb F (t + 1) p x)
    | isFalse _ => goG F t p xs (i - 2 ^ (t + 1))) = _
  cases Nat.decLt i (2 ^ (t + 1)) with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem goG_walk (t : Nat) (p : List R) : ∀ (xs : List R) (i : Nat),
    goG F t p xs i =
      walk (2 ^ (t + 1)) (fun r i => dotB (getW (cube (t + 1)) i) (symb F (t + 1) p (getL F.K.zero xs r))) 0 xs.length i
  | [], _ => rfl
  | x :: xs, i => by
    cases Nat.decLt i (2 ^ (t + 1)) with
    | isTrue h =>
      rw [goG_lt F t p x xs i h]
      show _ = walk _ _ 0 (xs.length + 1) i
      rw [walk_lt _ _ 0 xs.length i h]
      rfl
    | isFalse h =>
      rw [goG_ge F t p x xs i h]
      show _ = walk _ _ 0 (xs.length + 1) i
      rw [walk_ge _ _ 0 xs.length i h, walk_shift]
      exact goG_walk t p xs (i - 2 ^ (t + 1))

theorem evI_eq (x : Nat) (hx : x < F.els.length) : ∀ ps : List Nat, (∀ c, c ∈ ps → c < F.els.length) →
    evI (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero) x ps =
      enc F (ev F.K (decL F ps) (dec F x))
  | [], _ => rfl
  | c :: ps, h => by
    have hc : c < F.els.length := h c (List.Mem.head ps)
    have ih := evI_eq x hx ps (fun c' hc' => h c' (List.Mem.tail c hc'))
    show lk (tabL (addI F) F.els.length) c (lk (tabL (mulI F) F.els.length) x
        (evI (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero) x ps)) =
      enc F (F.K.add (dec F c) (F.K.mul (dec F x) (ev F.K (decL F ps) (dec F x))))
    rw [ih]
    unfold lk
    rw [tab_get (mulI F) _ x _ hx (enc_lt F _)]
    rw [tab_get (addI F) _ c _ hc (mulI_lt F _ _)]
    show enc F (F.K.add (dec F c) (dec F (mulI F x (enc F (ev F.K (decL F ps) (dec F x)))))) = _
    rw [mul_code, dec_enc]

theorem decL_cfIL : ∀ z : List Bool, decL F (cfIL (enc F F.K.zero) (enc F F.K.one) z) = cfL F z
  | [] => rfl
  | b :: z => by
    show dec F (cfI (enc F F.K.zero) (enc F F.K.one) b) :: decL F (cfIL (enc F F.K.zero) (enc F F.K.one) z) = cf F b :: cfL F z
    rw [decL_cfIL z]
    cases b with
    | true => exact congrArg (· :: cfL F z) (dec_enc F F.K.one)
    | false => exact congrArg (· :: cfL F z) (dec_enc F F.K.zero)

theorem cfIL_lt : ∀ (z : List Bool) (c : Nat), c ∈ cfIL (enc F F.K.zero) (enc F F.K.one) z → c < F.els.length
  | [], _, h => nomatch h
  | b :: z, c, h => by
    cases h with
    | head => cases b with
      | true => exact enc_lt F F.K.one
      | false => exact enc_lt F F.K.zero
    | tail _ h' => exact cfIL_lt z c h'

end

/-- **The bit function on plain data**: N elements, tables ta tm, indices i0 i1 of 0 and 1. -/
def bitGb (t N : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (i : Nat) : Bool :=
  walk (2 ^ (t + 1)) (fun r i => dotB (getW (cube (t + 1)) i) (binT (t + 1) (evI ta tm i0 r (cfIL i0 i1 z)))) 0 N i

section
variable {R : Type} (F : FFData R)

/-- **bitGb with the tables of F is bitG.** -/
theorem bitGb_eq (t : Nat) (z : List Bool) (i : Nat) :
    bitGb t F.els.length (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero) (enc F F.K.one) z i =
      bitG F t z i := by
  show _ = goG F t (cfL F z) F.els i
  rw [goG_walk]
  unfold bitGb
  refine walk_congr _ _ _ F.els.length 0 (fun r hr j => ?_) i
  rw [Nat.zero_add] at hr
  show dotB (getW (cube (t + 1)) j) (binT (t + 1) _) =
    dotB (getW (cube (t + 1)) j) (binT (t + 1) (enc F (ev F.K (cfL F z) (getL F.K.zero F.els r))))
  rw [evI_eq F r hr _ (cfIL_lt F z), decL_cfIL]
  rfl

end

/-- **The advice-bit checker on plain data.** -/
def chkLBb (t N : Nat) (ta tm : List (List Nat)) (i0 i1 q : Nat) (G : AF) (K : Nat) (A : List Nat) (bs z : List Bool) : Bool :=
  match Nat.ble K (agrH (bitGb t N ta tm i0 i1 z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => agreeB A bs z
  | false => false

section
variable {R : Type} (F : FFData R)

/-- **chkLBb with the tables of F is chkLB.** -/
theorem chkLBb_eq (t q : Nat) (G : AF) (K : Nat) (A : List Nat) (bs z : List Bool) :
    chkLBb t F.els.length (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero) (enc F F.K.one) q
      G K A bs z = chkLB F t q G K A bs z := by
  have ha : agrH (bitGb t F.els.length (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero)
      (enc F F.K.one) z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q) =
      agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q) :=
    agrH_congr _ _ _ _ (2 ^ q) 0 (fun j _ => bitGb_eq F t z j) (fun _ _ => rfl)
  unfold chkLBb chkLB
  rw [ha]
  cases Nat.ble K (agrH (bitG F t z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => rfl
  | false => rfl

end

end LibAccChkLBb

#print axioms LibAccChkLBb.walk_shift
#print axioms LibAccChkLBb.walk_congr
#print axioms LibAccChkLBb.walk_lt
#print axioms LibAccChkLBb.walk_ge
#print axioms LibAccChkLBb.goG_lt
#print axioms LibAccChkLBb.goG_ge
#print axioms LibAccChkLBb.goG_walk
#print axioms LibAccChkLBb.evI_eq
#print axioms LibAccChkLBb.decL_cfIL
#print axioms LibAccChkLBb.cfIL_lt
#print axioms LibAccChkLBb.bitGb_eq
#print axioms LibAccChkLBb.chkLBb_eq
