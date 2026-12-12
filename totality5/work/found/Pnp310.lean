/-
  T330 piece 310. found/Pnp310 -- the tableau depth of LX is exponential in n (route W, step W4c (2)).

  A polynomial expression e at 2^k is at most 2^(Ap e * k + Bp e) (pe_pow). The cost ecost of
  evaluating e is itself a polynomial expression EC e (ecost_eq). So the step bound pxN Fs cf n of
  the LX decider (Pnp283) is at most pe (QX ..) (2^(n+1)) (pxN_le), the tableau depth
  Tz (pxN Fs cf) n is at most pe (ZX ..) (2^(n+1)) (tz_pe), and hence at most
  2^(aZ * (n + 1) + bZ) with explicit aZ, bZ (tz_pow).
    * lt_pow2, Ap, Bp, pe_pow, EC, ecost_eq, FX, QX, fx_eq, pxN_le, ZX, tz_pe, aZ, bZ, tz_pow.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp309
import found.Pnp283

namespace Found.Pnp310

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp36 (ecost)
open Found.Owf132 (bndN)
open Found.Pnp54 (stepE)
open Found.Pnp283 (pxN)
open Found.Pnp294 (Tz)

theorem lt_pow2 : forall n : Nat, n < pow2 n
  | 0 => Nat.zero_lt_succ 0
  | n + 1 => Nat.lt_of_lt_of_le (Nat.succ_lt_succ (lt_pow2 n))
      (Nat.add_le_add_left (Found.Pnp302.pow2_pos n) (pow2 n))

def Ap : PE -> Nat
  | .x => 1
  | .c _ => 0
  | .add a b => Ap a + Ap b
  | .mul a b => Ap a + Ap b

def Bp : PE -> Nat
  | .x => 0
  | .c k => k
  | .add a b => Bp a + Bp b + 1
  | .mul a b => Bp a + Bp b

theorem le_mix (a b c d k : Nat) : a * k + c <= (a + b) * k + (c + d) := by
  rw [Found.Pnp98.add_mul']
  exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem le_mix' (a b c d k : Nat) : b * k + d <= (a + b) * k + (c + d) := by
  rw [Found.Pnp98.add_mul']
  exact Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem mix_eq (a b c d k : Nat) : (a + b) * k + (c + d) = (a * k + c) + (b * k + d) := by
  rw [Found.Pnp98.add_mul', Nat.add_assoc (a * k) (b * k) (c + d)]
  have e : b * k + (c + d) = c + (b * k + d) := by
    rw [<- Nat.add_assoc (b * k) c d, Nat.add_comm (b * k) c, Nat.add_assoc c (b * k) d]
  rw [e, <- Nat.add_assoc (a * k) c (b * k + d)]

theorem pe_pow (k : Nat) : forall e : PE, pe e (pow2 k) <= pow2 (Ap e * k + Bp e)
  | .x => by
    show pow2 k <= pow2 (1 * k + 0)
    rw [Nat.one_mul]
    exact Nat.le_refl _
  | .c c0 => by
    show c0 <= pow2 (0 * k + c0)
    rw [Nat.zero_mul, Nat.zero_add]
    exact Nat.le_of_lt (lt_pow2 c0)
  | .add a b => by
    show pe a (pow2 k) + pe b (pow2 k) <= pow2 ((Ap a + Ap b) * k + (Bp a + Bp b + 1))
    have ha := Nat.le_trans (pe_pow k a) (Found.Pnp64.pow2_mono _ _ (le_mix (Ap a) (Ap b) (Bp a) (Bp b) k))
    have hb := Nat.le_trans (pe_pow k b) (Found.Pnp64.pow2_mono _ _ (le_mix' (Ap a) (Ap b) (Bp a) (Bp b) k))
    rw [<- Nat.add_assoc]
    exact Nat.add_le_add ha hb
  | .mul a b => by
    show pe a (pow2 k) * pe b (pow2 k) <= pow2 ((Ap a + Ap b) * k + (Bp a + Bp b))
    rw [mix_eq, Found.Owf5.pow2_add]
    exact Nat.mul_le_mul (pe_pow k a) (pe_pow k b)

/-- The evaluation cost of e as a polynomial expression. -/
def EC : PE -> PE
  | .x => .add (.add (.mul (.c 4) .x) (.c 1)) (.add (.mul (.c 3) .x) (.c 1))
  | .c k => .c k
  | .add a b => .add (EC a) (EC b)
  | .mul a b => .add (EC a) (.add (.mul a (.add (EC b) (.c 2))) (.c 1))

theorem ecost_eq (n : Nat) : forall e : PE, ecost e n = pe (EC e) n
  | .x => rfl
  | .c _ => rfl
  | .add a b => by
    show ecost a n + ecost b n = pe (EC a) n + pe (EC b) n
    rw [ecost_eq n a, ecost_eq n b]
  | .mul a b => by
    show ecost a n + (pe a n * (ecost b n + 2) + 1) = pe (EC a) n + (pe a n * (pe (EC b) n + 2) + 1)
    rw [ecost_eq n a, ecost_eq n b]

section
variable (k : Nat) (cf : PE)

/-- The step bound with every argument replaced by v. -/
def FX (v : Nat) : Nat :=
  (13 * v + 11 * v + 6 + (3 * v + 1) + (3 * v + 1)) + (14 * v + 5 + bndN k cf v v)

def QX : PE :=
  .add (.add (.add (.add (.add (.mul (.c 13) .x) (.mul (.c 11) .x)) (.c 6)) (.add (.mul (.c 3) .x) (.c 1)))
      (.add (.mul (.c 3) .x) (.c 1)))
    (.add (.add (.mul (.c 14) .x) (.c 5))
      (.add (.add (.add (.add (.mul (.c 4) .x) (.c 2)) (.mul (.c k) (EC cf))) (.add (.mul (.c 3) .x) (.c 1)))
        (.mul (.c k) (.add (.mul (.c 8) cf) (.c 3)))))

theorem fx_eq (v : Nat) : FX k cf v = pe (QX k cf) v := by
  show _ = (13 * v + 11 * v + 6 + (3 * v + 1) + (3 * v + 1)) + (14 * v + 5 +
    ((4 * v + 2) + k * pe (EC cf) v + (3 * v + 1) + k * (8 * pe cf v + 3)))
  unfold FX bndN
  rw [ecost_eq]

def ZX : PE := .add (.mul (.add (QX k cf) (.c 1)) (comp stepE (.add .x (.add (QX k cf) (.c 1))))) .x

def aZ : Nat := Ap (ZX k cf)
def bZ : Nat := Bp (ZX k cf)

end

theorem bnd_le (k : Nat) (e : PE) (n L n' L' : Nat) (hn : n <= n') (hL : L <= L') : bndN k e n L <= bndN k e n' L' := by
  unfold bndN
  rw [ecost_eq, ecost_eq]
  have m4 : 4 * L + 2 <= 4 * L' + 2 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 4) hL) 2
  have m3 : 3 * L + 1 <= 3 * L' + 1 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 3) hL) 1
  have me : k * pe (EC e) n <= k * pe (EC e) n' := Nat.mul_le_mul (Nat.le_refl k) (pe_mono n n' hn (EC e))
  have mp : k * (8 * pe e n + 3) <= k * (8 * pe e n' + 3) :=
    Nat.mul_le_mul (Nat.le_refl k) (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 8) (pe_mono n n' hn e)) 3)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m4 me) m3) mp

theorem pxN_le (Fs : List (List Ins)) (cf : PE) (n : Nat) :
    pxN Fs cf n <= pe (QX Fs.length cf) (pow2 (n + 1)) := by
  rw [<- fx_eq]
  have hp : pow2 n <= pow2 (n + 1) := Nat.le_add_right _ _
  have hn1 : n + 1 <= pow2 n := lt_pow2 n
  have hn : n <= pow2 (n + 1) := Nat.le_trans (Nat.le_of_lt (lt_pow2 n)) hp
  have hm : pow2 n + (n + 1) <= pow2 (n + 1) := Nat.add_le_add_left hn1 (pow2 n)
  have l13 : 13 * pow2 n <= 13 * pow2 (n + 1) := Nat.mul_le_mul (Nat.le_refl 13) hp
  have l11 : 11 * n <= 11 * pow2 (n + 1) := Nat.mul_le_mul (Nat.le_refl 11) hn
  have l3 : 3 * (pow2 n + (n + 1)) + 1 <= 3 * pow2 (n + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 3) hm) 1
  have l14 : 14 * (pow2 n + (n + 1)) + 5 <= 14 * pow2 (n + 1) + 5 :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 14) hm) 5
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add l13 l11) 6) l3) l3)
    (Nat.add_le_add l14 (bnd_le Fs.length cf _ _ _ _ hm hm))

theorem tz_pe (Fs : List (List Ins)) (cf : PE) (n : Nat) :
    Tz (pxN Fs cf) n <= pe (ZX Fs.length cf) (pow2 (n + 1)) := by
  have h := pxN_le Fs cf n
  have hn : n <= pow2 (n + 1) := Nat.le_trans (Nat.le_of_lt (lt_pow2 n)) (Nat.le_add_right _ _)
  show (pxN Fs cf n + 1) * pe stepE (n + (pxN Fs cf n + 1)) + n <=
    (pe (QX Fs.length cf) (pow2 (n + 1)) + 1) * pe (comp stepE (.add .x (.add (QX Fs.length cf) (.c 1)))) (pow2 (n + 1)) +
      pow2 (n + 1)
  rw [pe_comp]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right h 1)
    (pe_mono _ _ (Nat.add_le_add hn (Nat.add_le_add_right h 1)) stepE)) hn

theorem tz_pow (Fs : List (List Ins)) (cf : PE) (n : Nat) :
    Tz (pxN Fs cf) n <= pow2 (aZ Fs.length cf * (n + 1) + bZ Fs.length cf) :=
  Nat.le_trans (tz_pe Fs cf n) (pe_pow (n + 1) (ZX Fs.length cf))

end Found.Pnp310

#print axioms Found.Pnp310.lt_pow2
#print axioms Found.Pnp310.le_mix
#print axioms Found.Pnp310.le_mix'
#print axioms Found.Pnp310.mix_eq
#print axioms Found.Pnp310.pe_pow
#print axioms Found.Pnp310.ecost_eq
#print axioms Found.Pnp310.fx_eq
#print axioms Found.Pnp310.bnd_le
#print axioms Found.Pnp310.pxN_le
#print axioms Found.Pnp310.tz_pe
#print axioms Found.Pnp310.tz_pow
