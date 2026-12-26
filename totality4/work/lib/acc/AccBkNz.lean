/-
  lib/acc/AccBkNz.lean — T46 shared library, P vs NP cell 5' (round 969, W66deg D1). **Bit j of the count has nonzero
  product functional on every assignment with 2^j zero positions.** red: differentiating at every position of a
  repetition-free list L of zero positions turns B (cnt) into (AND of z over L) && Dk |L| B (cnt of the cleared input)
  (cstep of AccB3Nz, list induction). Dk_pow: over F2 the 2^j-th difference is the shift by 2^j; bk j (bit j via
  repeated halving) flips under + 2^j (bk_flip), so Dk (2^j) (bk j) = 1 (Dk_bk). bk_nz: for |L| = 2^j distinct
  positions below n and JL L beta (0 on L, 1 or 2 elsewhere), Lf (JL L beta) n (bk j (cnt)) != 0.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB3Nz
namespace LibAccBkNz
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf Lf_congr)
open LibAccSubXor (upd cntB)
open LibAccB3Lf (der upd_ne upd_self upd_comm Cg)
open LibAccB3Nz (D cstep)

def memL : List Nat → Nat → Bool
  | [], _ => false
  | p :: L, i => Nat.beq i p || memL L i

def ndL : List Nat → Prop
  | [] => True
  | p :: L => memL L p = false ∧ ndL L

def AL : List Nat → (Nat → Bool) → Bool
  | [], _ => true
  | p :: L, z => z p && AL L z

def KL : List Nat → (Nat → Bool) → (Nat → Bool)
  | [], z => z
  | p :: L, z => upd (KL L z) p false

def Dk : Nat → (Nat → Bool) → Nat → Bool
  | 0, B => B
  | k + 1, B => D (Dk k B)

theorem AL_congr : ∀ (L : List Nat) (z z' : Nat → Bool), (∀ i, z i = z' i) → AL L z = AL L z'
  | [], _, _, _ => rfl
  | p :: L, z, z', h => by
    show (z p && AL L z) = (z' p && AL L z')
    rw [h p, AL_congr L z z' h]

theorem KL_congr : ∀ (L : List Nat) (z z' : Nat → Bool), (∀ i, z i = z' i) → ∀ i, KL L z i = KL L z' i
  | [], _, _, h => h
  | p :: L, z, z', h => LibAccB3Lf.upd_congr _ _ p false (KL_congr L z z' h)

theorem ne_of_mem (L : List Nat) (q p : Nat) (h : memL (q :: L) p = false) : q ≠ p ∧ memL L p = false := by
  have h' : (Nat.beq p q || memL L p) = false := h
  cases e1 : Nat.beq p q
  · rw [e1] at h'
    exact ⟨fun e => by rw [e, LibMod.beq_self] at e1; exact Bool.noConfusion e1, h'⟩
  · rw [e1] at h'; exact Bool.noConfusion h'

theorem AL_upd : ∀ (L : List Nat) (p : Nat), memL L p = false → ∀ z b, AL L (upd z p b) = AL L z
  | [], _, _, _, _ => rfl
  | q :: L, p, h, z, b => by
    obtain ⟨hq, hL⟩ := ne_of_mem L q p h
    show (upd z p b q && AL L (upd z p b)) = (z q && AL L z)
    rw [upd_ne z p q b hq, AL_upd L p hL z b]

theorem KL_upd : ∀ (L : List Nat) (p : Nat), memL L p = false → ∀ z b i, KL L (upd z p b) i = upd (KL L z) p b i
  | [], _, _, _, _, _ => rfl
  | q :: L, p, h, z, b, i => by
    obtain ⟨hq, hL⟩ := ne_of_mem L q p h
    show upd (KL L (upd z p b)) q false i = upd (upd (KL L z) q false) p b i
    exact (LibAccB3Lf.upd_congr _ _ q false (KL_upd L p hL z b) i).trans (upd_comm (KL L z) q p false b hq i)

/-- **Differentiating at every zero position in a list.** -/
theorem red (J : Nat → Nat) (n : Nat) (B : Nat → Bool) : ∀ (L : List Nat),
    (∀ p, memL L p = true → J p = 0 ∧ p < n) → ndL L →
    Lf J n (fun z => B (cntB z n)) = Lf J n (fun z => AL L z && Dk L.length B (cntB (KL L z) n))
  | [], _, _ => Lf_congr J n _ _ (fun _ => rfl)
  | p :: L, hJ, hnd => by
    have hp : memL (p :: L) p = true := by show (Nat.beq p p || memL L p) = true; rw [LibMod.beq_self]; rfl
    have hL : ∀ q, memL L q = true → J q = 0 ∧ q < n := fun q hq => hJ q (by
      show (Nat.beq q p || memL L q) = true; rw [hq, Bool.or_true])
    rw [red J n B L hL hnd.2]
    exact cstep J n p (hJ p hp).1 (hJ p hp).2 (AL L) (KL L) (Dk L.length B)
      (AL_congr L) (KL_congr L) (AL_upd L p hnd.1) (KL_upd L p hnd.1)

/-- shifted xor difference. -/
def E (M : Nat) (f : Nat → Bool) : Nat → Bool := fun c => xor (f c) (f (c + M))

theorem Dk_congr : ∀ (k : Nat) (f g : Nat → Bool), (∀ c, f c = g c) → ∀ c, Dk k f c = Dk k g c
  | 0, _, _, h => h
  | k + 1, f, g, h => fun c => by
    show xor (Dk k f c) (Dk k f (c + 1)) = xor (Dk k g c) (Dk k g (c + 1))
    rw [Dk_congr k f g h c, Dk_congr k f g h (c + 1)]

theorem Dk_add (a : Nat) : ∀ (b : Nat) (f : Nat → Bool) (c : Nat), Dk (b + a) f c = Dk b (Dk a f) c
  | 0, f, c => by rw [Nat.zero_add]; rfl
  | b + 1, f, c => by
    have e : b + 1 + a = b + a + 1 := by lib_nat
    rw [e]
    show xor (Dk (b + a) f c) (Dk (b + a) f (c + 1)) = xor (Dk b (Dk a f) c) (Dk b (Dk a f) (c + 1))
    rw [Dk_add a b f c, Dk_add a b f (c + 1)]

/-- Over F2, the 2^j-th difference is the shift by 2^j. -/
theorem Dk_pow : ∀ (j : Nat) (f : Nat → Bool) (c : Nat), Dk (2 ^ j) f c = E (2 ^ j) f c
  | 0, f, c => rfl
  | j + 1, f, c => by
    have e : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      show 2 ^ j * 2 = 2 ^ j + 2 ^ j
      generalize 2 ^ j = M; lib_nat
    rw [e, Dk_add (2 ^ j) (2 ^ j) f c, Dk_pow j (Dk (2 ^ j) f) c]
    show xor (Dk (2 ^ j) f c) (Dk (2 ^ j) f (c + 2 ^ j)) = xor (f c) (f (c + (2 ^ j + 2 ^ j)))
    rw [Dk_pow j f c, Dk_pow j f (c + 2 ^ j)]
    show xor (xor (f c) (f (c + 2 ^ j))) (xor (f (c + 2 ^ j)) (f (c + 2 ^ j + 2 ^ j))) = xor (f c) (f (c + (2 ^ j + 2 ^ j)))
    rw [Nat.add_assoc]
    cases f c <;> cases f (c + 2 ^ j) <;> cases f (c + (2 ^ j + 2 ^ j)) <;> rfl

def half : Nat → Nat
  | 0 => 0
  | 1 => 0
  | c + 2 => half c + 1

theorem half_add2 (c : Nat) : ∀ m, half (c + (m + m)) = half c + m
  | 0 => rfl
  | m + 1 => by
    have e : c + (m + 1 + (m + 1)) = (c + (m + m)) + 2 := by lib_nat
    rw [e]
    show half (c + (m + m)) + 1 = half c + (m + 1)
    rw [half_add2 c m]; rfl

/-- bit j of c. -/
def bk : Nat → Nat → Bool
  | 0, c => LibAccB2Cnf.par c
  | j + 1, c => bk j (half c)

theorem par_add1 : ∀ c, LibAccB2Cnf.par (c + 1) = !LibAccB2Cnf.par c := LibAccB2Cnf.par_succ

theorem bk_flip : ∀ (j c : Nat), bk j (c + 2 ^ j) = !bk j c
  | 0, c => par_add1 c
  | j + 1, c => by
    show bk j (half (c + 2 ^ j * 2)) = !bk j (half c)
    have e : c + 2 ^ j * 2 = c + (2 ^ j + 2 ^ j) := by generalize 2 ^ j = M; lib_nat
    rw [e, half_add2, bk_flip j (half c)]

/-- **The 2^j-th xor difference of bit j is identically 1.** -/
theorem Dk_bk (j c : Nat) : Dk (2 ^ j) (bk j) c = true := by
  rw [Dk_pow]
  show xor (bk j c) (bk j (c + 2 ^ j)) = true
  rw [bk_flip]; cases bk j c <;> rfl

theorem AL_andQ : ∀ (L : List Nat) (n : Nat), (∀ p, memL L p = true → p < n) → ∀ z,
    AL L z = LibAccB3Lf.andQ (memL L) z n := by
  intro L n hL z
  cases hz : LibAccB3Lf.andQ (memL L) z n
  · cases ha : AL L z
    · rfl
    · have := LibAccB3Nz.andQ_of (memL L) z n (fun i _ hq => al_mem L z ha i hq)
      rw [hz] at this; exact Bool.noConfusion this
  · have t := LibAccB3Nz.andQ_true (memL L) z n hz
    exact al_of L z (fun i hq => t i (hL i hq) hq)
where
  al_mem : ∀ (L : List Nat) (z : Nat → Bool), AL L z = true → ∀ i, memL L i = true → z i = true
    | [], _, _, _, h => Bool.noConfusion h
    | p :: L, z, h, i, hi => by
      have h' : (z p && AL L z) = true := h
      cases e1 : z p
      · rw [e1] at h'; exact Bool.noConfusion h'
      · rw [e1] at h'
        have hi' : (Nat.beq i p || memL L i) = true := hi
        cases e2 : Nat.beq i p
        · rw [e2] at hi'; exact al_mem L z h' i hi'
        · rw [Nat.eq_of_beq_eq_true e2]; exact e1
  al_of : ∀ (L : List Nat) (z : Nat → Bool), (∀ i, memL L i = true → z i = true) → AL L z = true
    | [], _, _ => rfl
    | p :: L, z, h => by
      show (z p && AL L z) = true
      rw [h p (by show (Nat.beq p p || memL L p) = true; rw [LibMod.beq_self]; rfl),
        al_of L z (fun i hi => h i (by show (Nat.beq i p || memL L i) = true; rw [hi, Bool.or_true]))]
      rfl

/-- the zero assignment on a list. -/
def JL (L : List Nat) (β : Nat → Bool) : Nat → Nat := fun i => cond (memL L i) 0 (cond (β i) 2 1)

/-- **Bit j of the count has nonzero product functional on every assignment with 2^j distinct zero positions.** -/
theorem bk_nz (j n : Nat) (L : List Nat) (β : Nat → Bool) (hlen : L.length = 2 ^ j) (hnd : ndL L)
    (hlt : ∀ p, memL L p = true → p < n) :
    Lf (JL L β) n (fun z => bk j (cntB z n)) ≠ .z := by
  have hz : ∀ i, memL L i = true → JL L β i = 0 := fun i h => by
    show cond (memL L i) 0 (cond (β i) 2 1) = 0; rw [h]; rfl
  have hk : ∀ i, memL L i = false → pw (JL L β i) ≠ .o := fun i h => by
    show pw (cond (memL L i) 0 (cond (β i) 2 1)) ≠ .o; rw [h]; cases β i <;> exact F4.noConfusion
  rw [red (JL L β) n (bk j) L (fun p hp => ⟨hz p hp, hlt p hp⟩) hnd]
  refine LibAccB3Lf.and_nz (JL L β) (memL L) hz hk n _ (fun z => ?_)
  rw [hlen, Dk_bk, Bool.and_true]
  exact AL_andQ L n hlt z

end LibAccBkNz

#print axioms LibAccBkNz.memL
#print axioms LibAccBkNz.ndL
#print axioms LibAccBkNz.AL
#print axioms LibAccBkNz.KL
#print axioms LibAccBkNz.Dk
#print axioms LibAccBkNz.AL_congr
#print axioms LibAccBkNz.KL_congr
#print axioms LibAccBkNz.ne_of_mem
#print axioms LibAccBkNz.AL_upd
#print axioms LibAccBkNz.KL_upd
#print axioms LibAccBkNz.red
#print axioms LibAccBkNz.E
#print axioms LibAccBkNz.Dk_congr
#print axioms LibAccBkNz.Dk_add
#print axioms LibAccBkNz.Dk_pow
#print axioms LibAccBkNz.half
#print axioms LibAccBkNz.half_add2
#print axioms LibAccBkNz.bk
#print axioms LibAccBkNz.par_add1
#print axioms LibAccBkNz.bk_flip
#print axioms LibAccBkNz.Dk_bk
#print axioms LibAccBkNz.AL_andQ
#print axioms LibAccBkNz.JL
#print axioms LibAccBkNz.bk_nz
