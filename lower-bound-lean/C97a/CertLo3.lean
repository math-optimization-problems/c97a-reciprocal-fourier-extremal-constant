module

public import C97a.CertLoCore
import C97a.CertLo15

@[expose] public section

namespace ErdosC97a

lemma loBlock_15 : checkLoBlock4 15 = true := by decide +kernel
lemma loBlock_16 : checkLoBlock4 16 = true := by decide +kernel
lemma loBlock_17 : checkLoBlock4 17 = true := by decide +kernel
lemma loBlock_18 : checkLoBlock4 18 = true := by decide +kernel
lemma loBlock_19 : checkLoBlock4 19 = true := by decide +kernel

end ErdosC97a
