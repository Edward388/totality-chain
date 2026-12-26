/-
  lib/acc/AccSeedT.lean — T46 shared library, P vs NP cell 3 support (round 1158, request of window 5). The seed list
  of one prime read from finite tables only. A field is given by STab (L codes, zero and one codes, addition and
  multiplication tables as lists of rows); powers, n*1, the trace, the residue search, the coefficient vectors and
  the seed list (seedTT) use table lookups only. For the tables of a field (tabsOf F, filled once by the field
  operations through LibAccFieldTable.tabL) every step agrees with the code versions of LibAccSeedCode, and the seed
  list equals the field seed list (seedTT_eq). Hence seedFT = seedF (seedFT_eq) and seedDT = seedD (seedDT_eq).
    STab, addT, mulT, pwT, castT, trcT, idxT, coefT, vecT, vecsTT, rgL, seedTT, tabsOf, seedFT, seedDT
    seedTT_eq, seedFT_eq, seedDT_eq (and list lemmas mapL_mapL, prodL_map, tupL_map, pos_map)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedCode
import lib.acc.AccSeedD
namespace LibAccSeedT
set_option autoImplicit false
open DetChain LibRing LibKumTower LibAccFieldTable LibASFrob LibAccFqVec LibAccFqOr LibAccFqRounds LibAccSeedCode

/-- A finite field given by tables on codes 0 .. L - 1: zero code, one code, addition and multiplication tables. -/
structure STab where
  L : Nat
  z : Nat
  o : Nat
  ta : List (List Nat)
  tm : List (List Nat)

section Tab
variable (T : STab)

def addT (i j : Nat) : Nat := getL 0 (getL [] T.ta i) j
def mulT (i j : Nat) : Nat := getL 0 (getL [] T.tm i) j

def pwT (i : Nat) : Nat → Nat
  | 0 => T.o
  | n + 1 => mulT T (pwT i n) i

def castT : Nat → Nat
  | 0 => T.z
  | n + 1 => addT T T.o (castT n)

def trcT (p1 c : Nat) : Nat → Nat
  | 0 => T.z
  | e + 1 => addT T c (pwT T (trcT p1 c e) (p1 + 1))

def idxT (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cond (Nat.beq (castT T n) t) n (idxT t n)

def coefT (k E x y i : Nat) : Nat := idxT T (trcT T k (mulT T y (pwT T x i)) E) (k + 1)

def vecT (k E x y : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, n + 1 => coefT T k E x y i :: vecT k E x y (i + 1) n

def vecsTT (k E n : Nat) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | pr :: τ => vecT T k E pr.1 pr.2 0 n :: vecsTT k E n τ

/-- the codes 0, ..., L - 1. -/
def rgL (L : Nat) : List Nat := rowFrom (fun i => i) 0 L

/-- **The seed list read from the tables only.** -/
def seedTT (k E n t : Nat) : List (List (List Nat)) := mapL (vecsTT T k E n) (tupL (prodL (rgL T.L) (rgL T.L)) t)

end Tab

section Field
variable {R : Type} (F : FFData R)

/-- the tables of a field. -/
def tabsOf : STab := ⟨F.els.length, zeroC F, oneC F, tabL (addI F) F.els.length, tabL (mulI F) F.els.length⟩

theorem addT_eq (i j : Nat) (hi : i < F.els.length) (hj : j < F.els.length) : addT (tabsOf F) i j = addI F i j :=
  tab_get (addI F) _ i j hi hj

theorem mulT_eq (i j : Nat) (hi : i < F.els.length) (hj : j < F.els.length) : mulT (tabsOf F) i j = mulI F i j :=
  tab_get (mulI F) _ i j hi hj

theorem pwC_lt (i n : Nat) : pwC F i n < F.els.length := by rw [pw_code]; exact enc_lt F _
theorem castC_lt (n : Nat) : castC F n < F.els.length := by rw [cast_code]; exact enc_lt F _
theorem trcC_lt (p1 c e : Nat) : trcC F p1 c e < F.els.length := by rw [trc_code]; exact enc_lt F _

theorem pwT_eq (i : Nat) (hi : i < F.els.length) : ∀ n, pwT (tabsOf F) i n = pwC F i n
  | 0 => rfl
  | n + 1 => by
    show mulT (tabsOf F) (pwT (tabsOf F) i n) i = mulI F (pwC F i n) i
    rw [pwT_eq i hi n, mulT_eq F _ _ (pwC_lt F i n) hi]

theorem castT_eq : ∀ n, castT (tabsOf F) n = castC F n
  | 0 => rfl
  | n + 1 => by
    show addT (tabsOf F) (oneC F) (castT (tabsOf F) n) = addI F (oneC F) (castC F n)
    rw [castT_eq n]
    exact addT_eq F _ _ (enc_lt F _) (castC_lt F n)

theorem trcT_eq (p1 c : Nat) (hc : c < F.els.length) : ∀ e, trcT (tabsOf F) p1 c e = trcC F p1 c e
  | 0 => rfl
  | e + 1 => by
    show addT (tabsOf F) c (pwT (tabsOf F) (trcT (tabsOf F) p1 c e) (p1 + 1)) = addI F c (pwC F (trcC F p1 c e) (p1 + 1))
    rw [trcT_eq p1 c hc e, pwT_eq F _ (trcC_lt F p1 c e), addT_eq F _ _ hc (pwC_lt F _ _)]

theorem idxT_eq (t : Nat) : ∀ n, idxT (tabsOf F) t n = idxC F t n
  | 0 => rfl
  | n + 1 => by
    show cond (Nat.beq (castT (tabsOf F) n) t) n (idxT (tabsOf F) t n) = cond (Nat.beq (castC F n) t) n (idxC F t n)
    rw [castT_eq F n, idxT_eq t n]

theorem coefT_eq (k E x y i : Nat) (hx : x < F.els.length) (hy : y < F.els.length) :
    coefT (tabsOf F) k E x y i = coefC F k E x y i := by
  show idxT (tabsOf F) (trcT (tabsOf F) k (mulT (tabsOf F) y (pwT (tabsOf F) x i)) E) (k + 1) =
    idxC F (trcC F k (mulI F y (pwC F x i)) E) (k + 1)
  rw [pwT_eq F x hx, mulT_eq F _ _ hy (pwC_lt F x i), trcT_eq F k _ (mulI_lt F _ _), idxT_eq]

theorem vecT_eq (k E x y : Nat) (hx : x < F.els.length) (hy : y < F.els.length) :
    ∀ i n, vecT (tabsOf F) k E x y i n = vecC F k E x y i n
  | _, 0 => rfl
  | i, n + 1 => by
    show coefT (tabsOf F) k E x y i :: vecT (tabsOf F) k E x y (i + 1) n = coefC F k E x y i :: vecC F k E x y (i + 1) n
    rw [coefT_eq F k E x y i hx hy, vecT_eq k E x y hx hy (i + 1) n]

theorem vecsTT_eq (k E n : Nat) : ∀ τ : List (R × R), vecsTT (tabsOf F) k E n (mapL (encP F) τ) = @vecsT R F.dec F.K k E n τ
  | [] => rfl
  | pr :: τ => by
    show vecT (tabsOf F) k E (enc F pr.1) (enc F pr.2) 0 n :: vecsTT (tabsOf F) k E n (mapL (encP F) τ) = _
    rw [vecT_eq F k E _ _ (enc_lt F _) (enc_lt F _), vecsTT_eq k E n τ, vec_code]
    rfl

end Field

/-! ## List bookkeeping. -/

section Lists
variable {A B C : Type}

theorem mapL_mapL (f : A → B) (g : B → C) : ∀ l : List A, mapL g (mapL f l) = mapL (fun a => g (f a)) l
  | [] => rfl
  | a :: l => by show g (f a) :: mapL g (mapL f l) = g (f a) :: mapL (fun a => g (f a)) l; rw [mapL_mapL f g l]

theorem mapL_congr (f g : A → B) : ∀ l : List A, (∀ a, a ∈ l → f a = g a) → mapL f l = mapL g l
  | [], _ => rfl
  | a :: l, h => by
    show f a :: mapL f l = g a :: mapL g l
    rw [h a (List.Mem.head l), mapL_congr f g l (fun b hb => h b (List.Mem.tail a hb))]

theorem mapL_app (f : A → B) : ∀ l m : List A, mapL f (l ++ m) = mapL f l ++ mapL f m
  | [], _ => rfl
  | a :: l, m => by show f a :: mapL f (l ++ m) = f a :: (mapL f l ++ mapL f m); rw [mapL_app f l m]

theorem bindL_map (f : A → B) (g : B → List C) : ∀ l : List A, bindL g (mapL f l) = bindL (fun a => g (f a)) l
  | [] => rfl
  | a :: l => by
    show g (f a) ++ bindL g (mapL f l) = g (f a) ++ bindL (fun a => g (f a)) l
    rw [bindL_map f g l]

theorem mapL_bindL (h : B → C) (g : A → List B) : ∀ l : List A, mapL h (bindL g l) = bindL (fun a => mapL h (g a)) l
  | [] => rfl
  | a :: l => by
    show mapL h (g a ++ bindL g l) = mapL h (g a) ++ bindL (fun a => mapL h (g a)) l
    rw [mapL_app, mapL_bindL h g l]

theorem bindL_congr (g g' : A → List B) : ∀ l : List A, (∀ a, g a = g' a) → bindL g l = bindL g' l
  | [], _ => rfl
  | a :: l, h => by show g a ++ bindL g l = g' a ++ bindL g' l; rw [h a, bindL_congr g g' l h]

theorem prodL_map (f : A → B) (xs ys : List A) :
    prodL (mapL f xs) (mapL f ys) = mapL (fun p => (f p.1, f p.2)) (prodL xs ys) := by
  show bindL (fun x => mapL (fun y => (x, y)) (mapL f ys)) (mapL f xs) =
    mapL (fun p => (f p.1, f p.2)) (bindL (fun x => mapL (fun y => (x, y)) ys) xs)
  rw [bindL_map, mapL_bindL]
  exact bindL_congr _ _ xs (fun x => by rw [mapL_mapL, mapL_mapL])

theorem tupL_map (f : A → B) (l : List A) : ∀ t, tupL (mapL f l) t = mapL (mapL f) (tupL l t)
  | 0 => rfl
  | t + 1 => by
    show bindL (fun a => mapL (fun τ => a :: τ) (tupL (mapL f l) t)) (mapL f l) =
      mapL (mapL f) (bindL (fun a => mapL (fun τ => a :: τ) (tupL l t)) l)
    rw [bindL_map, mapL_bindL, tupL_map f l t]
    exact bindL_congr _ _ l (fun a => by rw [mapL_mapL, mapL_mapL]; rfl)

theorem rowFrom_succ : ∀ N s, mapL (fun i => i + 1) (rowFrom (fun i => i) s N) = rowFrom (fun i => i) (s + 1) N
  | 0, _ => rfl
  | N + 1, s => by
    show (s + 1) :: mapL (fun i => i + 1) (rowFrom (fun i => i) (s + 1) N) = (s + 1) :: rowFrom (fun i => i) (s + 1 + 1) N
    rw [rowFrom_succ N (s + 1)]

theorem pos_map (d : DecidableEq A) : ∀ l : List A, LibPoly.Dist l → mapL (fun x => posL d x l) l = rgL l.length
  | [], _ => rfl
  | a :: l, ⟨h1, h2⟩ => by
    show posL d a (a :: l) :: mapL (fun x => posL d x (a :: l)) l = 0 :: rowFrom (fun i => i) 1 l.length
    rw [pos_eq d a a l rfl, mapL_congr _ (fun x => posL d x l + 1) l (fun x hx => pos_ne d x a l (h1 x hx)),
      ← mapL_mapL (fun x => posL d x l) (fun i => i + 1), pos_map d l h2]
    exact congrArg (List.cons 0) (rowFrom_succ l.length 0)

end Lists

section Field2
variable {R : Type} (F : FFData R)

theorem rg_enc : rgL (tabsOf F).L = mapL (enc F) F.els := (pos_map F.dec F.els F.dist).symm

/-- **The table seed list equals the field seed list.** -/
theorem seedTT_eq (k E n t : Nat) :
    seedTT (tabsOf F) k E n t = mapL (@vecsT R F.dec F.K k E n) (tupL (prodL F.els F.els) t) := by
  show mapL (vecsTT (tabsOf F) k E n) (tupL (prodL (rgL (tabsOf F).L) (rgL (tabsOf F).L)) t) = _
  rw [rg_enc, prodL_map, tupL_map, mapL_mapL]
  exact mapL_congr _ _ _ (fun τ _ => vecsTT_eq F k E n τ)

end Field2

open LibAccFieldTowerD LibAccSeedD LibZp in
/-- **The seed function of one prime from tables:** seedFT e B t q hp reads only the tables of the field of size
  (q + 1)^(e + 1), and equals seedF. -/
def seedFT (e B t q : Nat) (hp : Prime1 q) : List (List (List Nat)) := seedTT (tabsOf (ffD q hp (e + 1)).2) q (e + 1) B t

open LibAccFieldTowerD LibAccSeedD LibZp in
theorem seedFT_eq (e B t q : Nat) (hp : Prime1 q) : seedFT e B t q hp = seedF e B t q hp :=
  seedTT_eq (ffD q hp (e + 1)).2 q (e + 1) B t

open LibAccFieldTowerD LibAccSeedD LibZp in
/-- **The seed function with the field part read from tables** (same case split as seedD). -/
def seedDT (e B t q : Nat) : List (List (List Nat)) :=
  match Nat.decLe 1 q with
  | isFalse _ => []
  | isTrue h1 => match Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse _ => []
    | isTrue he => seedFT e B t q (pr_of q h1 he)

open LibAccFieldTowerD LibAccSeedD LibZp in
theorem seedDT_eq (e B t q : Nat) : seedDT e B t q = seedD e B t q := by
  unfold seedDT seedD
  cases Nat.decLe 1 q with
  | isFalse _ => rfl
  | isTrue h1 =>
    cases Nat.decEq (LibAccFactorD.lpk (q + 1) + 2) (q + 1) with
    | isFalse _ => rfl
    | isTrue he => exact seedFT_eq e B t q _

end LibAccSeedT

#print axioms LibAccSeedT.addT_eq
#print axioms LibAccSeedT.mulT_eq
#print axioms LibAccSeedT.pwC_lt
#print axioms LibAccSeedT.castC_lt
#print axioms LibAccSeedT.trcC_lt
#print axioms LibAccSeedT.pwT_eq
#print axioms LibAccSeedT.castT_eq
#print axioms LibAccSeedT.trcT_eq
#print axioms LibAccSeedT.idxT_eq
#print axioms LibAccSeedT.coefT_eq
#print axioms LibAccSeedT.vecT_eq
#print axioms LibAccSeedT.vecsTT_eq
#print axioms LibAccSeedT.mapL_mapL
#print axioms LibAccSeedT.mapL_congr
#print axioms LibAccSeedT.mapL_app
#print axioms LibAccSeedT.bindL_map
#print axioms LibAccSeedT.mapL_bindL
#print axioms LibAccSeedT.bindL_congr
#print axioms LibAccSeedT.prodL_map
#print axioms LibAccSeedT.tupL_map
#print axioms LibAccSeedT.rowFrom_succ
#print axioms LibAccSeedT.pos_map
#print axioms LibAccSeedT.rg_enc
#print axioms LibAccSeedT.seedTT_eq
#print axioms LibAccSeedT.seedFT_eq
#print axioms LibAccSeedT.seedDT_eq
