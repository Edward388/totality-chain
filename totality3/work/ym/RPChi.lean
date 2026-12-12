/-
  ym/RPChi — T45, G35c: reflection positivity of every SU(2) character kernel: for unit quaternions xs and any F,
    Σ_{x,y ∈ xs} F(x) F(y) χ_n(2 x·y) ≥ 0,
  via the Gram list of GramChi.gram_chi (weights C(n,j)/C(n,k) ≥ 0) and YMChain.rp_nonneg. Lean 4 core only, no axioms.
-/
import ym.GramChi
import ym.ChangeVar2D

namespace RPChi

open DetChain LibRing LibSum Homog HomogId CxPair YMChain GramChi

variable {R : Type} (K : CRing R) (O : ORing K) (F : OField.OF K O)

def Pos : Positivity K where
  nn := fun x => O.le K.zero x
  nn_sq := fun x => SUInv.sq_nn K O x
  nn_add := fun a b ha hb => by have := O.add_le_add _ _ _ _ ha hb; rw [K.zero_add] at this; exact this
  nn_mul := fun a b ha hb => O.mul_nonneg _ _ ha hb
  nn_zero := O.le_refl _

def re (n k j : Nat) (g : SU R) : R := (Mat (GramChi.CK K) (SUM2.toM2 K g) n k j).1
def im (n k j : Nat) (g : SU R) : R := (Mat (GramChi.CK K) (SUM2.toM2 K g) n k j).2

def LJ (n k : Nat) : List Nat → List (R × (SU R → R))
  | [] => []
  | j :: js => (w K O F n j k, re K n k j) :: (w K O F n j k, im K n k j) :: LJ n k js

def LK (n : Nat) : List Nat → List (R × (SU R → R))
  | [] => []
  | k :: ks => LJ K O F n k (rng (n + 1)) ++ LK n ks

theorem ker_LJ (n k : Nat) (g h : SU R) : ∀ js : List Nat, ker K (LJ K O F n k js) g h
    = sum (toSemi K) (fun j => K.mul (w K O F n j k) (K.add (K.mul (re K n k j g) (re K n k j h))
        (K.mul (im K n k j g) (im K n k j h)))) js
  | [] => rfl
  | j :: js => by
    show K.add (K.mul (K.mul (w K O F n j k) (re K n k j g)) (re K n k j h))
      (K.add (K.mul (K.mul (w K O F n j k) (im K n k j g)) (im K n k j h)) (ker K (LJ K O F n k js) g h)) = _
    rw [ker_LJ n k g h js]
    show _ = K.add (K.mul (w K O F n j k) (K.add (K.mul (re K n k j g) (re K n k j h)) (K.mul (im K n k j g) (im K n k j h))))
      (sum (toSemi K) (fun j => K.mul (w K O F n j k) (K.add (K.mul (re K n k j g) (re K n k j h))
        (K.mul (im K n k j g) (im K n k j h)))) js)
    generalize sum (toSemi K) (fun j => K.mul (w K O F n j k) (K.add (K.mul (re K n k j g) (re K n k j h))
        (K.mul (im K n k j g) (im K n k j h)))) js = Z
    lib_ring

theorem ker_LK (n : Nat) (g h : SU R) : ∀ ks : List Nat, ker K (LK K O F n ks) g h
    = sum (toSemi K) (fun k => sum (toSemi K) (fun j => K.mul (w K O F n j k) (K.add (K.mul (re K n k j g) (re K n k j h))
        (K.mul (im K n k j g) (im K n k j h)))) (rng (n + 1))) ks
  | [] => rfl
  | k :: ks => by
    show ker K (LJ K O F n k (rng (n + 1)) ++ LK K O F n ks) g h = _
    unfold ker; rw [sumK_append]
    show K.add (ker K _ g h) (ker K _ g h) = _
    rw [ker_LJ, ker_LK n g h ks]; rfl

theorem w_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n j k : Nat) (hk : k < n + 1) :
    O.le K.zero (w K O F n j k) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (F.inv_pos _ (SU2CharExp.cN_nn K O h1 _) (castC_ne K O h1 h10 n k hk))

theorem allNN_LJ (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n k : Nat) (hk : k < n + 1) :
    ∀ js, AllNN K (Pos K O) (LJ K O F n k js)
  | [] => trivial
  | j :: js => ⟨w_nn K O F h1 h10 n j k hk, w_nn K O F h1 h10 n j k hk, allNN_LJ h1 h10 n k hk js⟩

theorem allNN_app' {X : Type} (P : Positivity K) : ∀ L1 L2 : List (R × (X → R)), AllNN K P L1 → AllNN K P L2 → AllNN K P (L1 ++ L2)
  | [], _, _, h2 => h2
  | _ :: L1, L2, h1, h2 => ⟨h1.1, allNN_app' P L1 L2 h1.2 h2⟩

theorem allNN_LK (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) :
    ∀ ks, (∀ k, k ∈ ks → k < n + 1) → AllNN K (Pos K O) (LK K O F n ks)
  | [], _ => trivial
  | k :: ks, hks => allNN_app' K (Pos K O) _ _ (allNN_LJ K O F h1 h10 n k (hks k (List.Mem.head _)) _)
      (allNN_LK h1 h10 n ks (fun k' hk' => hks k' (List.Mem.tail _ hk')))

/-- **reflection positivity of the χ_n kernel on unit quaternions** -/
theorem rp_chi (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) (Fx : SU R → R) (xs : List (SU R))
    (hu : ∀ x, memL x xs → snrm K x = K.one) :
    O.le K.zero (sumK K (fun x => sumK K (fun y => K.mul (K.mul (Fx x) (Fx y))
      (ChiBound.c K (K.add (ChiGram.dot4 K (q4 x) (q4 y)) (ChiGram.dot4 K (q4 x) (q4 y))) n)) xs) xs) := by
  have h := rp_nonneg K (Pos K O) Fx xs (LK K O F n (rng (n + 1)))
    (allNN_LK K O F h1 h10 n _ (fun k hk => LibBinom.mem_rng hk))
  have e : ∀ x, memL x xs → ∀ y, memL y xs → ker K (LK K O F n (rng (n + 1))) x y
      = ChiBound.c K (K.add (ChiGram.dot4 K (q4 x) (q4 y)) (ChiGram.dot4 K (q4 x) (q4 y))) n := by
    intro x hx y hy
    rw [ker_LK, gram_chi K O F h1 h10 x y (hu x hx) (hu y hy) n]; rfl
  rw [ChangeVar2D.sumK_ext_mem K _ _ xs (fun x hx => ChangeVar2D.sumK_ext_mem K _ _ xs (fun y hy => by
    show K.mul _ (ker K _ x y) = _; rw [e x hx y hy]))] at h
  exact h

end RPChi

#print axioms RPChi.ker_LK
#print axioms RPChi.rp_chi
