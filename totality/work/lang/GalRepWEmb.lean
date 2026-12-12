/-
  lang/GalRepWEmb — integer-coefficient representations (GalRep.GalRepL) as W-coefficient ones (GalRepW) with
  h = y, i.e. W = ℤ_ℓ[y]/(y) = ℤ_ℓ (P2a of the LGL model table, first part: the representation itself).
  The bridge is evaluation at y = 0 (the constant coefficient): a ≡ b in ℤ[y]/(y, m) as soon as the constant
  coefficients are congruent mod m.
    embM A                     the integer matrix A with constant entries [a]
    eqw_of_cf0                 cf a 0 − cf b 0 = m k ⇒ EqW [0,1] m a b
    cf0_emb, cf0_mm, cf0_id    constant coefficients of the entries of embM A, of products, of the identity
    matEqW_of                  MatEqMod of the constant coefficients ⇒ MatEqW [0,1]
    toLevW, toW                LevelRep ↦ LevelRepW, GalRepL ↦ GalRepW (h = y)
    coefIrr_y                  CoefIrr ℓ y
  Lean 4 core plus lang/GalRepW, lang/SplitI; proofs by hand (lib_int), no axioms.
-/
import lang.GalRepW
import lang.SplitI

namespace GalRepWEmb

open NumField GalFin GalRep GalRepW ZPDeg ZPDeg3 ZPRed

/-- the integer a as a constant polynomial. -/
def emb1 (a : Int) : ZP := [a]

/-- a row of integers as a row of constant polynomials. -/
def embR (r : List Int) : List ZP := r.map emb1

/-- an integer matrix as a matrix over ℤ[y]. -/
def embM (A : Mat) : MatW := A.map embR

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

theorem mem_map_ex {α β : Type} (f : α → β) (y : β) :
    ∀ l : List α, y ∈ l.map f → Exists fun x : α => x ∈ l ∧ y = f x
  | [], h => nomatch h
  | x :: l, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head l, rfl⟩
    | tail _ h' =>
      match mem_map_ex f y l h' with
      | ⟨z, hz, e⟩ => exact ⟨z, List.Mem.tail x hz, e⟩

theorem cf_drop1 : ∀ (p : ZP) (i : Nat), cf (p.drop 1) i = cf p (i + 1)
  | [], i => by
    show cf [] i = cf [] (i + 1)
    rw [cf_nil, cf_nil]
  | _ :: _, _ => rfl

/-- **constant coefficients decide congruence modulo (y, m)**. -/
theorem eqw_of_cf0 (m : Int) (p q : ZP) (k : Int) (h : cf p 0 - cf q 0 = m * k) : EqW [0, 1] m p q := by
  refine ⟨(addZ p (negZ q)).drop 1, ?_⟩
  intro i
  match i with
  | 0 =>
    refine ⟨k, ?_⟩
    have h0 : cf (mulZ [0, 1] ((addZ p (negZ q)).drop 1)) 0 = 0 :=
      cf_mul_rep_low 1 ((addZ p (negZ q)).drop 1) 1 0 (Nat.succ_pos 0)
    rw [h0, cf_addZ, cf_negZ, ← h]
    lib_int
  | i + 1 =>
    refine ⟨0, ?_⟩
    have h1 : cf (mulZ [0, 1] ((addZ p (negZ q)).drop 1)) (i + 1) = 1 * cf ((addZ p (negZ q)).drop 1) i :=
      cf_mul_rep 1 ((addZ p (negZ q)).drop 1) 1 i
    rw [h1, cf_drop1]
    lib_int

theorem cf0_nth_emb : ∀ (r : List Int) (j : Nat), cf (nthL [] (embR r) j) 0 = cf r j
  | [], j => by
    show cf [] 0 = cf [] j
    rw [cf_nil, cf_nil]
  | _ :: _, 0 => rfl
  | _ :: r, j + 1 => cf0_nth_emb r j

/-- entries of embM A have constant coefficient the entries of A. -/
theorem cf0_emb : ∀ (A : Mat) (i j : Nat), cf (entW (embM A) i j) 0 = entry A i j
  | [], i, j => by
    show cf [] 0 = cf (rowAt [] i) j
    show cf [] 0 = cf [] j
    rw [cf_nil, cf_nil]
  | r :: _, 0, j => cf0_nth_emb r j
  | _ :: A, i + 1, j => cf0_emb A i j

/-- rows of a list of rows built from integer data. -/
theorem cf0_rows {β : Type} (f : β → List ZP) (f' : β → List Int)
    (hf : ∀ x j, cf (nthL [] (f x) j) 0 = cf (f' x) j) :
    ∀ (A : List β) (i j : Nat), cf (nthL [] (nthL [] (A.map f) i) j) 0 = cf (rowAt (A.map f') i) j
  | [], i, j => by
    show cf [] 0 = cf (rowAt [] i) j
    show cf [] 0 = cf [] j
    rw [cf_nil, cf_nil]
  | x :: _, 0, j => hf x j
  | _ :: A, i + 1, j => cf0_rows f f' hf A i j

/-- the same for the rows of embM A. -/
theorem cf0_rowsE (f : List ZP → List ZP) (f' : List Int → List Int)
    (hf : ∀ r j, cf (nthL [] (f (embR r)) j) 0 = cf (f' r) j) :
    ∀ (A : Mat) (i j : Nat), cf (nthL [] (nthL [] ((embM A).map f) i) j) 0 = cf (rowAt (A.map f') i) j
  | [], i, j => by
    show cf [] 0 = cf (rowAt [] i) j
    show cf [] 0 = cf [] j
    rw [cf_nil, cf_nil]
  | r :: _, 0, j => hf r j
  | _ :: A, i + 1, j => cf0_rowsE f f' hf A i j

/-- entries of a list of polynomials built from integer data. -/
theorem cf0_cols {β : Type} (g : β → ZP) (g' : β → Int) (hg : ∀ x, cf (g x) 0 = g' x) :
    ∀ (L : List β) (j : Nat), cf (nthL [] (L.map g) j) 0 = cf (L.map g') j
  | [], j => by
    show cf [] 0 = cf [] j
    rw [cf_nil, cf_nil]
  | x :: _, 0 => hg x
  | _ :: L, j + 1 => cf0_cols g g' hg L j

theorem cf0_dot (j : Nat) : ∀ (r : List Int) (B : Mat),
    cf (dotW (embR r) (colW (embM B) j)) 0 = dotI r (colI B j)
  | [], _ => cf_nil 0
  | _ :: _, [] => cf_nil 0
  | a :: r, row :: B => by
    show cf (addZ (mulZ [a] (nthL [] (embR row) j)) (dotW (embR r) (colW (embM B) j))) 0
      = a * cf row j + dotI r (colI B j)
    rw [cf_addZ, cf_mul_zero, cf0_nth_emb, cf0_dot j r B]
    rfl

/-- products: constant coefficients of mmW of embedded matrices are the entries of mmI. -/
theorem cf0_mm (n : Nat) (A B : Mat) (i j : Nat) :
    cf (entW (mmW n (embM A) (embM B)) i j) 0 = entry (mmI n A B) i j :=
  cf0_rowsE (fun r => (List.range n).map (fun j => dotW r (colW (embM B) j)))
    (fun r => (List.range n).map (fun j => dotI r (colI B j)))
    (fun r j' => cf0_cols (fun j => dotW (embR r) (colW (embM B) j)) (fun j => dotI r (colI B j))
      (fun j => cf0_dot j r B) (List.range n) j') A i j

theorem cf0_if (b : Bool) : cf (if b = true then [1] else []) 0 = if b = true then (1 : Int) else 0 := by
  cases b <;> rfl

/-- the identity. -/
theorem cf0_id (n i j : Nat) : cf (entW (idW n) i j) 0 = entry (idI n) i j :=
  cf0_rows (fun i => (List.range n).map (fun j => if i == j then [1] else []))
    (fun i => (List.range n).map (fun j => if i == j then (1 : Int) else 0))
    (fun i j' => cf0_cols (fun j => if i == j then [1] else []) (fun j => if i == j then (1 : Int) else 0)
      (fun j => cf0_if (i == j)) (List.range n) j') (List.range n) i j

/-- **congruence of constant coefficients gives congruence in ℤ[y]/(y, m)**. -/
theorem matEqW_of (m : Int) (A B : MatW) (A' B' : Mat) (hl : A.length = B.length)
    (hA : ∀ i j, cf (entW A i j) 0 = entry A' i j) (hB : ∀ i j, cf (entW B i j) 0 = entry B' i j)
    (h : MatEqMod m A' B') : MatEqW [0, 1] m A B :=
  ⟨hl, fun i j => match h.2 i j with
    | ⟨k, hk⟩ => eqw_of_cf0 m _ _ k (by rw [hA, hB]; exact hk)⟩

theorem len_emb (A : Mat) : (embM A).length = A.length := len_map embR A

theorem len_mm (n : Nat) (A B : Mat) : (mmW n (embM A) (embM B)).length = (mmI n A B).length :=
  (len_map (fun r => (List.range n).map (fun j => dotW r (colW (embM B) j))) (embM A)).trans
    ((len_emb A).trans (len_map (fun r => (List.range n).map (fun j => dotI r (colI B j))) A).symm)

theorem len_id (n : Nat) : (idW n).length = (idI n).length :=
  (len_map (fun i => (List.range n).map (fun j => if i == j then [1] else [])) (List.range n)).trans
    (len_map (fun i => (List.range n).map (fun j => if i == j then (1 : Int) else 0)) (List.range n)).symm

theorem sq_emb (n : Nat) (A : Mat) (h : SqDims n A) : SqDimsW n (embM A) :=
  ⟨(len_emb A).trans h.1, fun row hr => match mem_map_ex embR row A hr with
    | ⟨r, hr', e⟩ => by rw [e]; exact (len_map emb1 r).trans (h.2 r hr')⟩

/-- a level of an integer representation as a level with W-coefficients, h = y. -/
def toLevW {F : NF} {ℓ n k : Nat} (R : LevelRep F ℓ n k) : LevelRepW F ℓ n k [0, 1] where
  L := R.L
  ι := R.ι
  gal := R.gal
  rho := fun i => embM (R.rho i)
  dims := fun i => sq_emb n (R.rho i) (R.dims i)
  inv := fun i hi => match R.inv i hi with
    | ⟨B, hB, h1, h2⟩ => ⟨embM B, sq_emb n B hB,
        matEqW_of _ _ _ _ _ ((len_mm n (R.rho i) B).trans (h1.1.trans (len_id n).symm))
          (cf0_mm n (R.rho i) B) (cf0_id n) h1,
        matEqW_of _ _ _ _ _ ((len_mm n B (R.rho i)).trans (h2.1.trans (len_id n).symm))
          (cf0_mm n B (R.rho i)) (cf0_id n) h2⟩
  hom := fun a b c ha hb hc hcomp =>
    matEqW_of _ _ _ (R.rho c) (mmI n (R.rho a) (R.rho b))
      ((len_emb (R.rho c)).trans ((R.hom a b c ha hb hc hcomp).1.trans (len_mm n (R.rho a) (R.rho b)).symm))
      (cf0_emb (R.rho c)) (cf0_mm n (R.rho a) (R.rho b)) (R.hom a b c ha hb hc hcomp)

/-- **an integer ℓ-adic representation as a W-coefficient one, W = ℤ_ℓ[y]/(y)**. -/
def toW {F : NF} {ℓ n : Nat} (ρ : GalRepL F ℓ n) : GalRepW F ℓ n [0, 1] where
  lev := fun k => toLevW (ρ.lev k)
  j := ρ.j
  over := ρ.over
  compat := fun k a b ha hb hr =>
    matEqW_of _ _ _ ((ρ.lev (k + 1)).rho a) ((ρ.lev k).rho b)
      ((len_emb _).trans ((ρ.compat k a b ha hb hr).1.trans (len_emb _).symm))
      (cf0_emb _) (cf0_emb _) (ρ.compat k a b ha hb hr)

/-- 1 · n = n (by recursion, no library lemma). -/
theorem one_mul' : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (one_mul' n)

/-- y gives W = ℤ_ℓ: irreducible already modulo ℓ (N = 0). -/
theorem coefIrr_y (ℓ : Nat) (h2 : 2 ≤ ℓ) : CoefIrr ℓ [0, 1] :=
  ⟨rfl, Nat.le_refl 1, ⟨0, fun a b ha hb he => by
    have e : ℓ ^ (0 + 1) = ℓ := one_mul' ℓ
    rw [e] at he
    exact (SplitI.irrmod_deg1 ℓ h2 [0, 1] rfl rfl).2.2 a b ha hb he⟩⟩

end GalRepWEmb

#print axioms GalRepWEmb.emb1
#print axioms GalRepWEmb.embR
#print axioms GalRepWEmb.embM
#print axioms GalRepWEmb.len_map
#print axioms GalRepWEmb.mem_map_ex
#print axioms GalRepWEmb.cf_drop1
#print axioms GalRepWEmb.eqw_of_cf0
#print axioms GalRepWEmb.cf0_nth_emb
#print axioms GalRepWEmb.cf0_emb
#print axioms GalRepWEmb.cf0_rows
#print axioms GalRepWEmb.cf0_rowsE
#print axioms GalRepWEmb.cf0_cols
#print axioms GalRepWEmb.cf0_dot
#print axioms GalRepWEmb.cf0_mm
#print axioms GalRepWEmb.cf0_if
#print axioms GalRepWEmb.cf0_id
#print axioms GalRepWEmb.matEqW_of
#print axioms GalRepWEmb.len_emb
#print axioms GalRepWEmb.len_mm
#print axioms GalRepWEmb.len_id
#print axioms GalRepWEmb.sq_emb
#print axioms GalRepWEmb.toLevW
#print axioms GalRepWEmb.toW
#print axioms GalRepWEmb.one_mul'
#print axioms GalRepWEmb.coefIrr_y
