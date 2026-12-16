module

public import C97a.CertLoCore
import C97a.CertLo4

@[expose] public section

namespace ErdosC97a

lemma loBlock_30 : checkLoBlock4 30 = true := by decide +kernel
lemma loBlock_31 : checkLoBlock4 31 = true := by decide +kernel
lemma loBlock_32 : checkLoBlock4 32 = true := by decide +kernel
lemma loBlock_33 : checkLoBlock4 33 = true := by decide +kernel
lemma loBlock_34 : checkLoBlock4 34 = true := by decide +kernel

end ErdosC97a
