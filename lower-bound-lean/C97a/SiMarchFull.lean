module

public import C97a.SiMarchStep
import C97a.CertHi2


@[expose] public section

open Real Finset

namespace ErdosC97a

def siStepUpFull (v0 : DIv) (cs : CIv) (curSi : DIv) : DIv × DIv × List DIv :=
  let pos := ile 1 v0.lo
  let invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  let Cs := siTaylorLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ []
  match sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ with
  | (⟨spl, sph⟩, ⟨sml, smh⟩) =>
    match fwiden (fsub curSi ⟨sml, smh⟩) siRemOne108Hi with
    | ⟨s0l, s0h⟩ =>
      match fwiden (fadd ⟨s0l, s0h⟩ ⟨spl, sph⟩) siRemOne108Hi with
      | ⟨nl, nh⟩ => (⟨nl, nh⟩, ⟨s0l, s0h⟩, Cs)

def siStepDownFull (v0 : DIv) (cs : CIv) (curSi : DIv) : DIv × DIv × List DIv :=
  let pos := ile 1 v0.lo
  let invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  let Cs := siTaylorLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ []
  match sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ with
  | (⟨spl, sph⟩, ⟨sml, smh⟩) =>
    match fwiden (fsub curSi ⟨spl, sph⟩) siRemOne108Hi with
    | ⟨s0l, s0h⟩ =>
      match fwiden (fadd ⟨s0l, s0h⟩ ⟨sml, smh⟩) siRemOne108Hi with
      | ⟨nl, nh⟩ => (⟨nl, nh⟩, ⟨s0l, s0h⟩, Cs)

lemma siStepUpFull_length (v0 : DIv) (cs : CIv) (curSi : DIv) :
    (siStepUpFull v0 cs curSi).2.2.length = 24 := by
  unfold siStepUpFull; dsimp only
  rw [siTaylorLoopFast_length, List.length_nil, Nat.zero_add, dPowFac108Lit_spec.1]

lemma siStepDownFull_length (v0 : DIv) (cs : CIv) (curSi : DIv) :
    (siStepDownFull v0 cs curSi).2.2.length = 24 := by
  unfold siStepDownFull; dsimp only
  rw [siTaylorLoopFast_length, List.length_nil, Nat.zero_add, dPowFac108Lit_spec.1]

lemma mem_siStepUpFull {v₀ : ℝ} {v0 : DIv} {cs : CIv} {curSi : DIv}
    (hv0 : v0.Mem S108 v₀) (hv0_nz : 0 < v0.lo ∨ v0.hi < 0)
    (hcs : cs.Mem S108 (Real.cos v₀) (Real.sin v₀))
    (hcur : curSi.Mem S108 (Si (v₀ - 3 * Real.pi / 4))) :
    let res := siStepUpFull v0 cs curSi
    res.1.Mem S108 (Si (v₀ + 3 * Real.pi / 4)) ∧
    res.2.1.Mem S108 (Si v₀) ∧
    res.2.2.length = 24 ∧
    (∀ j (hj : j < 24), (res.2.2[j]'(by rw [siStepUpFull_length]; exact hj)).Mem S108 ((3 * Real.pi / 4) * siE v₀ j / (((j + 1 : ℕ) : ℝ)))) := by
  have ⟨hv₀_ne, hinv0, hinvP, hinvN⟩ := mem_invAbs hv0 hv0_nz
  set pos := ile 1 v0.lo
  set invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  have hloop := mem_siTaylorLoopFast hv₀_ne hinv0 hinvP hinvN hcs.2 hcs.1
    dPowFac108Lit 0 ⟨0, 0⟩ [] rfl
    (fun k hk => by
      have hk24 : k < 24 := by rw [dPowFac108Lit_spec.1] at hk; exact hk
      simpa using dPowFac108Lit_spec.2 k hk24)
    (fun h => by omega) (fun _ h => by omega)
  set Cs := siTaylorLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ []
  have hlen : Cs.length = 24 := by
    simp [Cs, siTaylorLoopFast_length, dPowFac108Lit_spec.1]
  have hz0 : (⟨0, 0⟩ : DIv).Mem S108 0 := by simp [DIv.Mem]
  have hpm := mem_sumPm1Aux v₀ Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ 0 0
    (fun j hj => by simpa [Cs] using hloop j (by rw [dPowFac108Lit_spec.1]; omega)) hz0 hz0
  dsimp only at hpm
  rw [hlen, zero_add, zero_add] at hpm
  simp only [Nat.zero_add] at hpm
  have hrem_m := abs_Si_sub_taylor_le 24 v₀ (-(3 * Real.pi / 4))
  rw [abs_neg, abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_m
  have hrem_p := abs_Si_sub_taylor_le 24 v₀ (3 * Real.pi / 4)
  rw [abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_p
  have hsi_v0 : (fwiden (fsub curSi (sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩).2) siRemOne108Hi).Mem S108 (Si v₀) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fsub_eq]; exact DIv.mem_sub hcur hpm.2)
    have hrew : Si v₀ - (Si (v₀ - 3 * Real.pi / 4) -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1)) =
        -(Si (v₀ + -(3 * Real.pi / 4)) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1)) := by
      rw [show v₀ + -(3 * Real.pi / 4) = v₀ - 3 * Real.pi / 4 by ring]; ring
    rw [hrew, abs_neg]; exact hrem_m.trans mem_siRemOne108.2
  have hnext : (fwiden (fadd (fwiden (fsub curSi (sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩).2) siRemOne108Hi)
      (sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩).1) siRemOne108Hi).Mem S108 (Si (v₀ + 3 * Real.pi / 4)) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fadd_eq]; exact DIv.mem_add hsi_v0 hpm.1)
    have hrew : Si (v₀ + 3 * Real.pi / 4) - (Si v₀ +
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1)) =
        Si (v₀ + 3 * Real.pi / 4) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1) := by ring
    rw [hrew]; exact hrem_p.trans mem_siRemOne108.2
  dsimp only; unfold siStepUpFull; dsimp only
  cases hsp : sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ with
  | mk sp sm =>
    cases sp with | mk spl sph =>
    cases sm with | mk sml smh =>
    rw [hsp] at hsi_v0 hnext; dsimp only at hsi_v0 hnext ⊢
    cases hs0 : fwiden (fsub curSi ⟨sml, smh⟩) siRemOne108Hi with | mk s0l s0h =>
    rw [hs0] at hsi_v0 hnext; dsimp only at hsi_v0 hnext ⊢
    cases hn : fwiden (fadd ⟨s0l, s0h⟩ ⟨spl, sph⟩) siRemOne108Hi with | mk nl nh =>
    rw [hn] at hnext
    refine ⟨hnext, hsi_v0, hlen, fun j hj => ?_⟩
    exact hloop j (by rw [dPowFac108Lit_spec.1]; omega)

lemma mem_siStepDownFull {v₀ : ℝ} {v0 : DIv} {cs : CIv} {curSi : DIv}
    (hv0 : v0.Mem S108 v₀) (hv0_nz : 0 < v0.lo ∨ v0.hi < 0)
    (hcs : cs.Mem S108 (Real.cos v₀) (Real.sin v₀))
    (hcur : curSi.Mem S108 (Si (v₀ + 3 * Real.pi / 4))) :
    let res := siStepDownFull v0 cs curSi
    res.1.Mem S108 (Si (v₀ - 3 * Real.pi / 4)) ∧
    res.2.1.Mem S108 (Si v₀) ∧
    res.2.2.length = 24 ∧
    (∀ j (hj : j < 24), (res.2.2[j]'(by rw [siStepDownFull_length]; exact hj)).Mem S108 ((3 * Real.pi / 4) * siE v₀ j / (((j + 1 : ℕ) : ℝ)))) := by
  have ⟨hv₀_ne, hinv0, hinvP, hinvN⟩ := mem_invAbs hv0 hv0_nz
  set pos := ile 1 v0.lo
  set invAbs := fdivPos S108 ⟨S108, S108⟩ (if pos then v0 else fneg v0)
  have hloop := mem_siTaylorLoopFast hv₀_ne hinv0 hinvP hinvN hcs.2 hcs.1
    dPowFac108Lit 0 ⟨0, 0⟩ [] rfl
    (fun k hk => by
      have hk24 : k < 24 := by rw [dPowFac108Lit_spec.1] at hk; exact hk
      simpa using dPowFac108Lit_spec.2 k hk24)
    (fun h => by omega) (fun _ h => by omega)
  set Cs := siTaylorLoopFast invAbs cs.2 cs.1 pos dPowFac108Lit 0 ⟨0, 0⟩ []
  have hlen : Cs.length = 24 := by
    simp [Cs, siTaylorLoopFast_length, dPowFac108Lit_spec.1]
  have hz0 : (⟨0, 0⟩ : DIv).Mem S108 0 := by simp [DIv.Mem]
  have hpm := mem_sumPm1Aux v₀ Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ 0 0
    (fun j hj => by simpa [Cs] using hloop j (by rw [dPowFac108Lit_spec.1]; omega)) hz0 hz0
  dsimp only at hpm
  rw [hlen, zero_add, zero_add] at hpm
  simp only [Nat.zero_add] at hpm
  have hrem_m := abs_Si_sub_taylor_le 24 v₀ (-(3 * Real.pi / 4))
  rw [abs_neg, abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_m
  have hrem_p := abs_Si_sub_taylor_le 24 v₀ (3 * Real.pi / 4)
  rw [abs_of_pos (by positivity : 0 < 3 * Real.pi / 4)] at hrem_p
  have hsi_v0 : (fwiden (fsub curSi (sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩).1) siRemOne108Hi).Mem S108 (Si v₀) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fsub_eq]; exact DIv.mem_sub hcur hpm.1)
    have hrew : Si v₀ - (Si (v₀ + 3 * Real.pi / 4) -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1)) =
        -(Si (v₀ + 3 * Real.pi / 4) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (3 * Real.pi / 4) ^ (j + 1)) := by ring
    rw [hrew, abs_neg]; exact hrem_p.trans mem_siRemOne108.2
  have hnext : (fwiden (fadd (fwiden (fsub curSi (sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩).1) siRemOne108Hi)
      (sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩).2) siRemOne108Hi).Mem S108 (Si (v₀ - 3 * Real.pi / 4)) := by
    rw [siRemOne108Hi_eq, fwiden_eq]
    apply DIv.mem_widen (by rw [fadd_eq]; exact DIv.mem_add hsi_v0 hpm.2)
    have hrew : Si (v₀ - 3 * Real.pi / 4) - (Si v₀ +
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1)) =
        Si (v₀ + -(3 * Real.pi / 4)) - Si v₀ -
        ∑ j ∈ Finset.range 24, SiDerivTaylor v₀ j / (((j + 1 : ℕ) : ℝ)) * (-(3 * Real.pi / 4)) ^ (j + 1) := by
      rw [show v₀ + -(3 * Real.pi / 4) = v₀ - 3 * Real.pi / 4 by ring]; ring
    rw [hrew]; exact hrem_m.trans mem_siRemOne108.2
  dsimp only; unfold siStepDownFull; dsimp only
  cases hsp : sumPm1Aux Cs 0 ⟨0, 0⟩ ⟨0, 0⟩ with
  | mk sp sm =>
    cases sp with | mk spl sph =>
    cases sm with | mk sml smh =>
    rw [hsp] at hsi_v0 hnext; dsimp only at hsi_v0 hnext ⊢
    cases hs0 : fwiden (fsub curSi ⟨spl, sph⟩) siRemOne108Hi with | mk s0l s0h =>
    rw [hs0] at hsi_v0 hnext; dsimp only at hsi_v0 hnext ⊢
    cases hn : fwiden (fadd ⟨s0l, s0h⟩ ⟨sml, smh⟩) siRemOne108Hi with | mk nl nh =>
    rw [hn] at hnext
    refine ⟨hnext, hsi_v0, hlen, fun j hj => ?_⟩
    exact hloop j (by rw [dPowFac108Lit_spec.1]; omega)


def v0Plus108 (k m : ℕ) : DIv :=
  fdivNat (fscale (48 * (yNumArr.getD k 0 + (2 * (m : Int) + 1) * certDP64)) DIv.piIv108) certDP.toNat

def v0Minus108 (k m : ℕ) : DIv :=
  fdivNat (fscale (48 * (yNumArr.getD k 0 - (2 * (m : Int) + 1) * certDP64)) DIv.piIv108) certDP.toNat

def vEdgeMinus108 (k mEdge : ℕ) : DIv :=
  fdivNat (fscale (48 * (yNumArr.getD k 0 - 2 * (mEdge : Int) * certDP64)) DIv.piIv108) certDP.toNat

private lemma c97aCert_y_eq_getD (k : Fin certK) :
    c97aCert.y k = (yNumArr.getD k.val 0 : ℝ) / (certDP : ℝ) := by
  change (yNum k : ℝ) / (certDP : ℝ) = _
  congr 1; unfold yNum Array.getD
  simp [yNumArr_size, k.isLt]

lemma mem_v0Plus108 (k : Fin certK) (m : ℕ) :
    (v0Plus108 k.val m).Mem S108 (48 * Real.pi * (c97aCert.y k + ((2 * m + 1 : ℕ) : ℝ) / 64)) := by
  unfold v0Plus108; rw [fdivNat_eq, fscale_eq]
  have h := DIv.mem_divNat S108_pos
    (DIv.mem_scale (48 * (yNumArr.getD k.val 0 + (2 * (m : Int) + 1) * certDP64)) DIv.mem_piIv108)
    (q := certDP.toNat) (by decide)
  convert h using 1
  rw [c97aCert_y_eq_getD]; unfold certDP64 certDP; push_cast; ring

lemma mem_v0Minus108 (k : Fin certK) (m : ℕ) :
    (v0Minus108 k.val m).Mem S108 (48 * Real.pi * (c97aCert.y k - ((2 * m + 1 : ℕ) : ℝ) / 64)) := by
  unfold v0Minus108; rw [fdivNat_eq, fscale_eq]
  have h := DIv.mem_divNat S108_pos
    (DIv.mem_scale (48 * (yNumArr.getD k.val 0 - (2 * (m : Int) + 1) * certDP64)) DIv.mem_piIv108)
    (q := certDP.toNat) (by decide)
  convert h using 1
  rw [c97aCert_y_eq_getD]; unfold certDP64 certDP; push_cast; ring

lemma mem_vEdgeMinus108 (k : Fin certK) (mEdge : ℕ) :
    (vEdgeMinus108 k.val mEdge).Mem S108 (48 * Real.pi * (c97aCert.y k - (mEdge : ℝ) / 32)) := by
  unfold vEdgeMinus108; rw [fdivNat_eq, fscale_eq]
  have h := DIv.mem_divNat S108_pos
    (DIv.mem_scale (48 * (yNumArr.getD k.val 0 - 2 * (mEdge : Int) * certDP64)) DIv.mem_piIv108)
    (q := certDP.toNat) (by decide)
  convert h using 1
  rw [c97aCert_y_eq_getD]; unfold certDP64 certDP; push_cast; ring

def checkDIvSub (inner outer : DIv) : Bool :=
  ile outer.lo inner.lo && ile inner.hi outer.hi

lemma mem_of_checkDIvSub {S : Int} (hS : 0 < S) {x : ℝ} {inner outer : DIv}
    (hx : inner.Mem S x) (hsub : checkDIvSub inner outer = true) : outer.Mem S x := by
  simp only [checkDIvSub, Bool.and_eq_true, ile_eq_true_iff] at hsub
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hsub.1) hSR.le).trans hx.1,
         hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hsub.2) hSR.le)⟩

def vMkCosSinArr : Array CIv := #[
  (⟨71251537236635672883872228048828, 71251537236635672883872228048850⟩, ⟨-316599921209676719713943045633743, -316599921209676719713943045633722⟩),
  (⟨29868223776075936052580055594303, 29868223776075936052580055594325⟩, ⟨-323141116042232296505307917306303, -323141116042232296505307917306283⟩),
  (⟨88957279104012543256709567667427, 88957279104012543256709567667450⟩, ⟨312087959016313219932429264466509, 312087959016313219932429264466529⟩),
  (⟨-159445555242994838061202862578383, -159445555242994838061202862578362⟩, ⟨282647141471146436933684290373156, 282647141471146436933684290373177⟩),
  (⟨160679378826486424528452434018110, 160679378826486424528452434018132⟩, ⟨-281947564076180045967134969729799, -281947564076180045967134969729778⟩),
  (⟨310720418769496045950078582312623, 310720418769496045950078582312643⟩, ⟨-93622182351546345546068246016816, -93622182351546345546068246016796⟩),
  (⟨243250236888361426053395772197141, 243250236888361426053395772197162⟩, ⟨214805991355719025780397900320131, 214805991355719025780397900320151⟩),
  (⟨249620484946069454848999855577931, 249620484946069454848999855577952⟩, ⟨207369007240345102079448797430972, 207369007240345102079448797430992⟩),
  (⟨-121474770240014554015568022048008, -121474770240014554015568022047987⟩, ⟨-300925525443909229620631605788063, -300925525443909229620631605788042⟩),
  (⟨180287058212573141182866260704221, 180287058212573141182866260704244⟩, ⟨269831184835284467134968636528519, 269831184835284467134968636528540⟩),
  (⟨300591874585870469511372234130360, 300591874585870469511372234130380⟩, ⟨-122298064586114794539089269323876, -122298064586114794539089269323856⟩),
  (⟨151204355061259498755480700432422, 151204355061259498755480700432444⟩, ⟨-287140270040734195343994248486833, -287140270040734195343994248486812⟩),
  (⟨231754175981639156397917131595135, 231754175981639156397917131595156⟩, ⟨-227161382245373333299900439311814, -227161382245373333299900439311794⟩),
  (⟨271417229337670280728105995950834, 271417229337670280728105995950855⟩, ⟨-177890357488031603995186481693427, -177890357488031603995186481693406⟩)
]
def siLArr : Array DIv := #[
  ⟨308865892734346560949668416221875, 308865892734346560949668416221901⟩,
  ⟨272880169933243866581306369639000, 272880169933243866581306369639026⟩,
  ⟨589205495371684481464582770730626, 589205495371684481464582770730669⟩,
  ⟨540984541503260435613790887841593, 540984541503260435613790887841639⟩,
  ⟨385029725931089561296070067838085, 385029725931089561296070067838112⟩,
  ⟨530075560775438358370577678253525, 530075560775438358370577678253554⟩,
  ⟨600786690981264941632976028738373, 600786690981264941632976028738406⟩,
  ⟨600540468936606924891099406243949, 600540468936606924891099406243982⟩,
  ⟨129206087639537127083500551310902, 129206087639537127083500551310929⟩,
  ⟨599081654382092563195924282483909, 599081654382092563195924282483943⟩,
  ⟨516464682398791012820642878192255, 516464682398791012820642878192284⟩,
  ⟨376969013588485774936399354865238, 376969013588485774936399354865266⟩,
  ⟨446898681680677497363377679788243, 446898681680677497363377679788271⟩,
  ⟨484416088313489141101480883930980, 484416088313489141101480883931008⟩
]
def siRArr : Array DIv := #[
  ⟨-586668843338277722058991850123216, -586668843338277722058991850123174⟩,
  ⟨-580136870958922043947624381328897, -580136870958922043947624381328853⟩,
  ⟨-324047563273871024939501521480667, -324047563273871024939501521480641⟩,
  ⟨-87837346916801133737470580857402, -87837346916801133737470580857375⟩,
  ⟨-597512194537010797111639077131789, -597512194537010797111639077131754⟩,
  ⟨-587248101894125839623017989344479, -587248101894125839623017989344448⟩,
  ⟨-457395934000051895737279323332677, -457395934000051895737279323332650⟩,
  ⟨-463320735840907756392805340081642, -463320735840907756392805340081614⟩,
  ⟨-550074111062598044476733221237543, -550074111062598044476733221237500⟩,
  ⟨-401786626860944924366496008039913, -401786626860944924366496008039886⟩,
  ⟨-592116451471186613914996293051022, -592116451471186613914996293050994⟩,
  ⟨-596628333707459254807448310967736, -596628333707459254807448310967701⟩,
  ⟨-600982749887399408437433842948499, -600982749887399408437433842948468⟩,
  ⟨-598720993048497966888162055028504, -598720993048497966888162055028473⟩
]

end ErdosC97a
