/-
  T330 piece 2104. found/Pnp2104 -- the header test of y (route (a)-2, concrete checker H10 step (v),
  part (E3) of PNP_MAP note 91 progress 730): the header facts of the copied y that sound_accV
  (Pnp2103) asks (the skeleton tables at nodes 0 and 1 are zero, the value cells and pc entry of node 0
  read none and 0, the pc field and the zero fields are all false) are tests that certain fields of y
  are all false. hdrB is one Bool test of all of them (allR runs a test over the registers below K);
  hdr_sk, hdr_tv, hdr_pc and hdr_z give the five facts from hdrB = true.

  allR, allR_sound, and_l, and_r, zrow, sk_zero, hdrB, hdr_sk, hdr_tv, hdr_pc, hdr_z.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2103
import found.Pnp1356
import found.Pnp1778
import found.Pnp1388

namespace Found.Pnp2104

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1354 (allF)

/-- The test f holds at every register below K. -/
def allR : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | K + 1, f => allR K f && f K

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => cases h
  | true => rfl

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => cases h
  | true => exact h

theorem allR_sound : forall (K : Nat) (f : Nat -> Bool), allR K f = true -> forall r, r < K -> f r = true
  | 0, _, _, r, hr => absurd hr (Nat.not_lt_zero r)
  | K + 1, f, h, r, hr => by
    cases Nat.lt_or_ge r K with
    | inl hl => exact allR_sound K f (and_l h) r hl
    | inr hg =>
      have e : r = K := Nat.le_antisymm (Nat.le_of_lt_succ hr) hg
      rw [e]
      exact and_r h

/-- The three fields of the table cell of register r at node v are all false. -/
def zrow (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W v r : Nat) : Bool :=
  allF (Found.Pnp1415.tbT xs k psK s W W v r).1 && (allF (Found.Pnp1415.tbT xs k psK s W W v r).2.1 &&
    allF (Found.Pnp1415.tbT xs k psK s W W v r).2.2)

theorem sk_zero (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K v : Nat)
    (h : forall r, r < K -> zrow xs k psK s W v r = true) :
    Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) v = Found.Pnp740.skL (fun _ => (0, 0)) K := by
  refine Found.Pnp1388.skL_congr _ _ K (fun r hr => ?_)
  have hz := h r hr
  show (binV (Found.Pnp1415.tbT xs k psK s W W v r).1 + pw 2 s * binV (Found.Pnp1415.tbT xs k psK s W W v r).2.1,
    binV (Found.Pnp1415.tbT xs k psK s W W v r).2.2) = (0, 0)
  rw [Found.Pnp1356.allF_val _ (and_l hz), Found.Pnp1356.allF_val _ (and_l (and_r hz)),
    Found.Pnp1356.allF_val _ (and_r (and_r hz))]
  rfl

/-- The header test of y. -/
def hdrB (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W K : Nat) : Bool :=
  allR K (fun r => zrow xs k psK s W 0 r && (zrow xs k psK s W 1 r &&
      (allF (Found.Pnp1350.ownO xs k W (Ps r) (Found.Pnp1385.bitsW W 0)) &&
        allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA (Ps r) [])) W [])))) &&
    (allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA ps (Found.Pnp1385.bitsW W 0))) W []) &&
      allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA ps [])) W []))

theorem hdr_sk (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W K : Nat)
    (h : hdrB xs k psK Ps ps s W K = true) :
    Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) 0 = Found.Pnp740.skL (fun _ => (0, 0)) K /\
    Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) 1 = Found.Pnp740.skL (fun _ => (0, 0)) K :=
  ⟨sk_zero xs k psK s W K 0 (fun r hr => and_l (allR_sound K _ (and_l h) r hr)),
   sk_zero xs k psK s W K 1 (fun r hr => and_l (and_r (allR_sound K _ (and_l h) r hr)))⟩

theorem hdr_tv (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W K : Nat)
    (h : hdrB xs k psK Ps ps s W K = true) :
    Found.Pnp1502.pcTab xs k W ps 0 = 0 /\
      forall r i, r < K -> Found.Pnp731.nthC (Found.Pnp1479.tvF xs k W Ps 0 r) i = none :=
  ⟨Found.Pnp1356.allF_val _ (and_l (and_r h)),
   fun r i hr => Found.Pnp1778.nthC_zero _ (and_l (and_r (and_r (allR_sound K _ (and_l h) r hr)))) i⟩

theorem hdr_pc (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W K : Nat)
    (h : hdrB xs k psK Ps ps s W K = true) :
    allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA ps [])) W []) = true :=
  and_r (and_r h)

theorem hdr_z (xs : List (List Bool)) (k : Nat) (psK Ps : Nat -> List Bool) (ps : List Bool) (s W K : Nat)
    (h : hdrB xs k psK Ps ps s W K = true) :
    forall r, r < K -> allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA (Ps r) [])) W []) = true :=
  fun r hr => and_r (and_r (and_r (allR_sound K _ (and_l h) r hr)))

end Found.Pnp2104

#print axioms Found.Pnp2104.allR_sound
#print axioms Found.Pnp2104.sk_zero
#print axioms Found.Pnp2104.hdr_sk
#print axioms Found.Pnp2104.hdr_tv
#print axioms Found.Pnp2104.hdr_pc
#print axioms Found.Pnp2104.hdr_z
#print axioms Found.Pnp2104.and_l
#print axioms Found.Pnp2104.and_r
