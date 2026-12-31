/-
  T330 piece 3202. found/Pnp3202 -- chain 3, step C3-7 s4 (TLA9f-18j, route R2): the value bound of vecsT. The list
  vecs E n of all vectors of length n over E has |E|^n entries (len_vecs2), each of length n with entries from E
  (allBB_vecs). The natrec of vecsT has states (vecs E j, E) (vecs_run of Pnp3128); each step is a vcatT (vb_vcatT of
  Pnp3201), so vecsT satisfies the value bound when 1 <= |E|, |E| <= B, n <= B, |E|^n <= K and the codes fit in W
  (vb_vecsT).
    * pow_step, pow_mono, len_vecs2, allBB_vecs, cQL, codeQL, vb_vecsT.
  CIC dependence: none.
-/
import found.Pnp3201
namespace Found.Pnp3202
set_option autoImplicit false
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL codeL)
open Found.Pnp3007 (allBB cLL codeLL)
open Found.Pnp3128 (vcatT vecsT vecs_run)
open Found.Pnp3200 (allBB_mono cPN)
open Found.Pnp3201 (len_vcat allBB_vcat cQQ vb_vcatT)
open LibAccQElems (vecs)

theorem pow_step (b i : Nat) (hb : 1 <= b) : b ^ i <= b ^ (i + 1) :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul (Nat.le_refl (b ^ i)) hb)

theorem pow_mono (b i : Nat) (hb : 1 <= b) : forall n : Nat, Nat.le i n -> b ^ i <= b ^ n
  | _, .refl => Nat.le_refl _
  | n + 1, .step h => Nat.le_trans (pow_mono b i hb n h) (pow_step b n hb)

theorem len_vecs2 (E : List Nat) : forall n : Nat, (vecs E n).length = E.length ^ n
  | 0 => rfl
  | n + 1 => ((len_vcat (vecs E n) E).trans (congrArg (fun k => E.length * k) (len_vecs2 E n))).trans
      ((Nat.mul_comm _ _).trans (Nat.pow_succ _ _).symm)

theorem allBB_vecs (M : Nat) (E : List Nat) (hE : allB M E) : forall n : Nat, allBB M n (vecs E n)
  | 0 => ⟨⟨True.intro, Nat.le_refl 0⟩, True.intro⟩
  | n + 1 => allBB_vcat M n (n + 1) (vecs E n) (allBB_vecs M E hE n) (Nat.le_refl _) E hE

/-- the code bound of a (vector list, vector) state. -/
def cQL (M B K : Nat) : Nat := cLL M B K + cLL M B K + 2 + cL M B

theorem codeQL (M B K : Nat) (L : List (List Nat)) (e : List Nat) (hL : allBB M B L) (hn : L.length <= K)
    (he : allB M e) (hen : e.length <= B) : (cV (vc (.prod (.list (.list .nat)) (.list .nat)) ((L, e) : Ty.D (.prod (.list (.list .nat)) (.list .nat))))).length <= cQL M B K := by
  show (Found.Pnp4.enc (cV (vcL (vc (.list .nat)) L)) (cV (vcL vcN e))).length <= _
  rw [enc_len]
  have h1 := codeLL M B K L hL hn
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h1) (Nat.le_refl 2)) (codeL M B e he hen)

section
variable {G : List Ty}

/-- **the value bound of vecsT.** -/
theorem vb_vecsT (M B K W : Nat) (hM : 6 * M + 2 <= W) (hL : cL M B <= W) (hLL : cLL M B K <= W)
    (hPN : cPN M B K <= W) (hQQ : cQQ M B K <= W) (hQL : cQL M B K <= W)
    (E : Tm G (.list .nat)) (n : Tm G .nat) (r : Env G) (vE : VB W E r) (vn : VB W n r)
    (hEB : allB M (den E r)) (hE1 : 1 <= (den E r).length) (hEN : (den E r).length <= B)
    (hnB : Nat.le (den n r) B) (hEK : Nat.le (Nat.pow (den E r).length (den n r)) K) :
    VB W (vecsT E n) r := by
  generalize hEv : den E r = Ev at hEB hE1 hEN hEK
  have hK : forall i : Nat, Nat.le i (den n r) -> Ev.length ^ i <= K := fun i hi =>
    Nat.le_trans (pow_mono Ev.length i hE1 _ hi) hEK
  have hVB : forall i : Nat, Nat.le i B -> allBB M B (vecs Ev i) := fun i hi =>
    allBB_mono M i B hi _ (allBB_vecs M Ev hEB i)
  have hVK : forall i : Nat, Nat.le i (den n r) -> (vecs Ev i).length <= K := fun i hi =>
    Nat.le_trans (Nat.le_of_eq (len_vecs2 Ev i)) (hK i hi)
  have hnb : Nat.le (den n r) B := hnB
  have hfin := vecs_run (G := G) r Ev (den n r)
  have step : forall j : Nat, Nat.lt j (den n r) -> VB W (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list .nat))) ((vecs Ev j, Ev) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (Env.cons (t := .nat) j r)) := by
    intro j hj
    have hjn : Nat.le j (den n r) := Nat.le_of_lt hj
    have hjB : Nat.le j B := Nat.le_trans hjn hnb
    have v0 : VB W (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.var .z) (Env.cons (t := (.prod (.list (.list .nat)) (.list .nat))) ((vecs Ev j, Ev) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (Env.cons (t := .nat) j r)) :=
      Nat.le_trans (codeQL M B K _ Ev (hVB j hjB) (hVK j hjn) hEB hEN) hQL
    have vF : VB W (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.fst (.var .z)) (Env.cons (t := (.prod (.list (.list .nat)) (.list .nat))) ((vecs Ev j, Ev) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (Env.cons (t := .nat) j r)) :=
      ⟨by exact Nat.le_trans (codeLL M B K _ (hVB j hjB) (hVK j hjn)) hLL, v0⟩
    have vS : VB W (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.snd (.var .z)) (Env.cons (t := (.prod (.list (.list .nat)) (.list .nat))) ((vecs Ev j, Ev) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (Env.cons (t := .nat) j r)) :=
      ⟨by exact Nat.le_trans (codeL M B Ev hEB hEN) hL, v0⟩
    have hEK' : (Ev.length) * (vecs Ev j).length <= K :=
      Nat.le_trans (Nat.le_of_eq ((congrArg (fun k => Ev.length * k) (len_vecs2 Ev j)).trans
        ((Nat.mul_comm _ _).trans (Nat.pow_succ _ _).symm))) (hK (j + 1) hj)
    have vX := vb_vcatT M j B K W hM hL hLL hPN hQQ (Nat.le_trans hj hnb) (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.fst (.var .z)) (.snd (.var .z))
      (Env.cons (t := (.prod (.list (.list .nat)) (.list .nat))) ((vecs Ev j, Ev) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (Env.cons (t := .nat) j r)) vF vS (allBB_vecs M Ev hEB j) (hVK j hjn) hEB hEK'
    have hnew := (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list .nat)) => den (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list .nat))) s (Env.cons (t := .nat) j r))) (vecs_run (G := G) r Ev j)).symm.trans
      (vecs_run (G := G) r Ev (j + 1))
    refine ⟨?_, vX, vS⟩
    exact Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list .nat)) => (cV (vc (.prod (.list (.list .nat)) (.list .nat)) s)).length <= W) hnew)
      (Nat.le_trans (codeQL M B K _ Ev (hVB (j + 1) (Nat.le_trans hj hnb)) (hVK (j + 1) hj) hEB hEN) hQL)
  have h0 : Nat.le 0 (den n r) := Nat.zero_le _
  have vZ : VB W (G := G) (Tm.pair (Tm.cons (Tm.nil (t := .nat)) (Tm.nil (t := .list .nat))) E) r := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, vE⟩
    · show (cV (vc (.prod (.list (.list .nat)) (.list .nat)) (([[]], den E r) : Ty.D (.prod (.list (.list .nat)) (.list .nat))))).length <= W
      rw [hEv]
      exact Nat.le_trans (codeQL M B K _ Ev (hVB 0 (Nat.zero_le B)) (hVK 0 h0) hEB hEN) hQL
    · exact Nat.le_trans (codeLL M B K [[]] (hVB 0 (Nat.zero_le B)) (hVK 0 h0)) hLL
    · exact Nat.le_trans (codeL M B [] True.intro (Nat.zero_le B)) hL
    · exact Nat.le_trans (codeLL M B K [] True.intro (Nat.zero_le K)) hLL
  have hEr : den E r = Ev := hEv
  refine ⟨?_, ⟨?_, vn, vZ, fun j hj => ?_⟩⟩
  · show (cV (vc (.list (.list .nat)) (nrec ((([[]], den E r)) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (fun i s =>
      den (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (Env.cons s (Env.cons i r))) (den n r)).1)).length <= W
    rw [hEr]
    exact Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list .nat)) => (cV (vc (.list (.list .nat)) s.1)).length <= W) hfin)
      (Nat.le_trans (codeLL M B K _ (hVB _ hnb) (hVK _ (Nat.le_refl _))) hLL)
  · show (cV (vc (.prod (.list (.list .nat)) (.list .nat)) (nrec ((([[]], den E r)) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (fun i s =>
      den (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (Env.cons s (Env.cons i r))) (den n r)))).length <= W
    rw [hEr]
    exact Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list .nat)) => (cV (vc (.prod (.list (.list .nat)) (.list .nat)) s)).length <= W) hfin)
      (Nat.le_trans (codeQL M B K _ Ev (hVB _ hnb) (hVK _ (Nat.le_refl _)) hEB hEN) hQL)
  · show VB W (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (Env.cons (nrec ((([[]], den E r)) : Ty.D (.prod (.list (.list .nat)) (.list .nat))) (fun i s =>
      den (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (Env.cons s (Env.cons i r))) j) (Env.cons j r))
    rw [hEr]
    exact Eq.mpr (congrArg (fun s : Ty.D (.prod (.list (.list .nat)) (.list .nat)) => VB W (G := (.prod (.list (.list .nat)) (.list .nat) :: .nat :: G)) (.pair (vcatT (.fst (.var .z)) (.snd (.var .z))) (.snd (.var .z))) (Env.cons (t := (.prod (.list (.list .nat)) (.list .nat))) s (Env.cons (t := .nat) j r))) (vecs_run (G := G) r Ev j))
      (step j hj)

end

end Found.Pnp3202

#print axioms Found.Pnp3202.pow_step
#print axioms Found.Pnp3202.pow_mono
#print axioms Found.Pnp3202.len_vecs2
#print axioms Found.Pnp3202.allBB_vecs
#print axioms Found.Pnp3202.codeQL
#print axioms Found.Pnp3202.vb_vecsT
