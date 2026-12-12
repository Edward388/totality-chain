/-
  ym/AreaRT — T27, cycle 64: **the ℤ₂ area law for every R×T rectangular loop in every hypercubic box, any dimension**.
  Box n^(k+2) (directions < d, d ≥ 2), R×T loop with corner 0 :: 0 :: r (R, T < n), P any list of valid box plaquettes:
    min_RT       every surface C ⊆ P with ∂C = W_{R×T} has ≥ RT plaquettes (min_area with the RT half-space certificates)
    area_RT      with every link in ≤ D plaquettes of P, every plaquette on ≤ w links, s = 2^(Dw)·t, 2s ≤ 1:
                   N_W ≤ 2^(D|supp W|+1) · 2 s^(RT) · Z,   i.e. ⟨W_{R×T}⟩ ≤ 2^(D|supp W|+2) (2^(Dw) t)^(RT)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.PlaqDot

namespace AreaRT

open YMChain LinkIntegral GKS StrongZ2 S2cComp S2cSplit LatEnc LatList PlaqCert LoopCert CertIdx LoopDot PlaqDot SparseDot
  S2cFinal AnimalSum AnimalDeg AnimalSupp AnimalArea MinArea AreaExp

theorem len_upto : ∀ R, (upto R).length = R
  | 0 => rfl
  | R + 1 => by
    show (upto R ++ [R]).length = R + 1
    rw [AnimalLen.len_app, len_upto R]; rfl

theorem len_bind_const {B : Type} (F : Nat → List B) (c : Nat) (hF : ∀ a, (F a).length = c) :
    ∀ l : List Nat, (bindL l F).length = l.length * c
  | [] => (Nat.zero_mul c).symm
  | a :: l => by
    show (F a ++ bindL l F).length = (l.length + 1) * c
    rw [AnimalLen.len_app, hF a, len_bind_const F c hF l]
    generalize l.length = m
    lib_nat

theorem len_fsL (n d k R T : Nat) : (fsL n d k R T).length = R * T := by
  show (bindL (upto R) (fun i => (upto T).map (fun j => fv n d k i j))).length = R * T
  rw [len_bind_const _ T (fun i => by rw [AnimalArea.len_map2, len_upto]), len_upto]

theorem mem_fsL (n d k R T : Nat) (f : List Nat) (h : memL f (fsL n d k R T)) :
    ∃ i j, memL i (upto R) ∧ memL j (upto T) ∧ f = fv n d k i j := by
  obtain ⟨i, hi, hf⟩ := mem_bindL_inv _ f _ h
  obtain ⟨j, hj, e⟩ := mem_map_inv _ f _ hf
  exact ⟨i, j, hi, hj, e.symm⟩

def isPlaq (n d k : Nat) (q : List Nat) : Prop := ∃ v μ ν, validP n d k v μ ν ∧ q = plV n d k v μ ν

theorem one_each (n d k R T : Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hd : 2 ≤ d) :
    ∀ P : List (List Nat), (∀ q, memL q P → isPlaq n d k q) → oneEach P (fsL n d k R T)
  | [], _ => trivial
  | q :: P, h => by
    obtain ⟨v, μ, ν, hv, e⟩ := h q (Or.inl rfl)
    refine ⟨?_, one_each n d k R T hR hT hd P (fun q' hq' => h q' (Or.inr hq'))⟩
    rw [e]; exact plaq_one n d k R T v μ ν hv hR hT hd

/-- **Every surface of box plaquettes spanning the R×T loop has at least RT plaquettes.** -/
theorem min_RT (n d k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r)
    (hd : 2 ≤ d) (P : List (List Nat)) (hP : ∀ q, memL q P → isPlaq n d k q) :
    ∀ C : List Bool, P.length = C.length → evenAll (selS (Wv n d k R T r) P C) = true → R * T ≤ cnt C := by
  intro C hl he
  have := min_area (Wv n d k R T r) P (fsL n d k R T)
    (fun f hf => by
      obtain ⟨i, j, hi, hj, e⟩ := mem_fsL n d k R T f hf
      rw [e]; exact dot_loop n d k R T i j r hR hT hr hrv hd (upto_lt R i hi) (upto_lt T j hj))
    (one_each n d k R T hR hT hd P hP) C hl he
  rw [len_fsL] at this; exact this

theorem len_indV : ∀ (L k : Nat) (S : List Nat), (indV k L S).length = L
  | 0, _, _ => rfl
  | L + 1, k, S => congrArg Nat.succ (len_indV L (k + 1) S)

section Main
variable {R' : Type} (K : DetChain.CRing R') (O : ORing K)

/-- **ℤ₂ area law for R×T loops: ⟨W_{R×T}⟩ ≤ 2^(D|supp W|+2) (2^(Dw) t)^(RT), any box, any dimension.** -/
theorem area_RT (h1 : O.le K.zero K.one) (t : R') (ht : O.le K.zero t) (n d k R T : Nat) (r : List Nat)
    (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (hd : 2 ≤ d)
    (P : List (List Nat)) (hP : ∀ q, memL q P → isPlaq n d k q) (D w : Nat) (hD : allLe (degV P) D) (hw : allQ P w)
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * w)) K.one) t) (K.mul (nsm K (2 ^ (D * w)) K.one) t)) K.one) :
    O.le (N K t (Lt n d k) (Wv n d k R T r) P)
      (K.mul (K.mul (nsm K (2 ^ (D * nz (Wv n d k R T r) + 1)) K.one)
        (K.add (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) (R * T)) (pwR K (K.mul (nsm K (2 ^ (D * w)) K.one) t) (R * T))))
        (N K t (Lt n d k) (StrongZ2.zl (Lt n d k)) P)) :=
  wilson_exp K O h1 t ht (Lt n d k) (Wv n d k R T r) (len_indV _ _ _) P
    (fun q hq => by obtain ⟨v, μ, ν, _, e⟩ := hP q hq; rw [e]; exact len_indV _ _ _)
    D w (R * T) hD hw (min_RT n d k R T r hR hT hr hrv hd P hP) hs

end Main

end AreaRT

#print axioms AreaRT.len_upto
#print axioms AreaRT.len_bind_const
#print axioms AreaRT.len_fsL
#print axioms AreaRT.mem_fsL
#print axioms AreaRT.isPlaq
#print axioms AreaRT.one_each
#print axioms AreaRT.min_RT
#print axioms AreaRT.len_indV
#print axioms AreaRT.area_RT
