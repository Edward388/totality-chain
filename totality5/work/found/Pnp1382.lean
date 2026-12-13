/-
  T330 piece 1382. found/Pnp1382 -- the count check (route (a)-2, step (viii), PNP_MAP note 91
  progress 71): cntOk low n1 n2 g g3 lb s checks with binary additions (addL, Pnp1302) and list
  equality that n1 + n2 = lb, low + n1 + g = 2^s, that n2 or g is zero (allF), and n2 + g3 = 2^s
  (2^s written as s zero bits and a one bit). cnt_sound: an accepted check with binV lb the length of
  the window and lo = low + 2^s hi gives the hypotheses hn, h1, h2, h3 of load_winQ (Pnp1379),
  through cnt_h1, cnt_h2, cnt_h3 (Pnp1375). binV_pow: the value of s zero bits and a one bit).

  cntOk; binV_pow, or_split, cnt_sound.
    * cntOk; cnt_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1381
import found.Pnp1375
import found.Pnp1356
import found.Pnp1302

namespace Found.Pnp1382

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1352 (zB)
open Found.Pnp1353 (eqB eqB_sound)
open Found.Pnp1354 (allF)
open Found.Pnp1302 (addL binV_addL)
open Found.Pnp1380 (andT)

def cntOk (low n1 n2 g g3 lb : List Bool) (s : Nat) : Bool :=
  eqB (addL false n1 n2) lb && eqB (addL false (addL false low n1) g) (zB s ++ [true]) &&
    (allF n2 || allF g) && eqB (addL false n2 g3) (zB s ++ [true])

theorem binV_pow (s : Nat) : binV (zB s ++ [true]) = pw 2 s := by
  rw [Found.Pnp1234.binV_app, Found.Pnp1374.binV_zB, Found.Pnp1374.len_zB]
  show 0 + pw 2 s * 1 = pw 2 s
  rw [Nat.mul_one, Nat.zero_add]

theorem or_split : forall (a b : Bool), (a || b) = true -> a = true \/ b = true
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl
  | false, false, h => nomatch h

/-- An accepted count check gives the count hypotheses of load_winQ. -/
theorem cnt_sound (H : Nat -> List (Prod Nat Nat)) (w r : Nat) (low hi n1 n2 g g3 lb : List Bool)
    (hok : cntOk low n1 n2 g g3 lb low.length = true) (hlb : binV lb = (nthP (H w) r).2)
    (hlo : (nthP (H w) r).1 = binV low + pw 2 low.length * binV hi) :
    binV n1 + binV n2 = (nthP (H w) r).2 /\
    (nthP (H w) r).1 + binV n1 <= (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length /\
    (0 < binV n2 -> (nthP (H w) r).1 + binV n1 = (segI (pw 2 low.length) (nthP (H w) r).1 + 1) * pw 2 low.length) /\
    binV n2 <= pw 2 low.length := by
  have a1 := andT _ _ hok
  have a2 := andT _ _ a1.1
  have a3 := andT _ _ a2.1
  have e1 := eqB_sound _ _ a3.1
  have e2 := eqB_sound _ _ a3.2
  have e4 := eqB_sound _ _ a1.2
  have v1 : binV n1 + binV n2 = binV lb := by
    rw [<- e1, binV_addL]; exact (Nat.add_zero _).symm
  have v2 : binV low + binV n1 + binV g = pw 2 low.length := by
    rw [<- binV_pow, <- e2, binV_addL, binV_addL]; rfl
  have v4 : binV n2 + binV g3 = pw 2 low.length := by
    rw [<- binV_pow, <- e4, binV_addL]; rfl
  have hg : 0 < binV n2 -> binV g = 0 := fun hp => by
    cases or_split _ _ a2.2 with
    | inl hz => rw [Found.Pnp1356.allF_val n2 hz] at hp; exact absurd hp (Nat.lt_irrefl 0)
    | inr hz => exact Found.Pnp1356.allF_val g hz
  refine ⟨v1.trans hlb, ?_, ?_, Found.Pnp1375.cnt_h3 _ _ _ v4⟩
  · rw [hlo]; exact Found.Pnp1375.cnt_h1 low hi (binV n1) (binV g) v2
  · rw [hlo]; exact Found.Pnp1375.cnt_h2 low hi (binV n1) (binV n2) (binV g) v2 hg

end Found.Pnp1382

#print axioms Found.Pnp1382.binV_pow
#print axioms Found.Pnp1382.or_split
#print axioms Found.Pnp1382.cnt_sound
