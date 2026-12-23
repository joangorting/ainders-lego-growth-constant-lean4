module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_12 : checkGFRangeFast 864 936 = true := by decide +kernel
lemma gp_shard_12 : checkGPRangeFast 816 884 = true := by decide +kernel

end LegoMu.UBCert
