FROM python:3.12.11-bookworm@sha256:13c9584604a99ca134c4f41800f74ffc64ee6ac8cf555cf1e704a6087fc84f12 AS prepared
# Python's full Bookworm image supplies GCC, Make, binutils, libc headers and Git.
# All downloads are declared and SHA-256 verified by the checker before COPY.
# Build dependencies and the auditor from immutable source without candidates.
ENV PATH=/opt/lean/bin:/usr/local/bin:/usr/local/sbin:/usr/sbin:/usr/bin:/sbin:/bin
ENV LEAN_PREFIX=/opt/lean PYTHONDONTWRITEBYTECODE=1 MATHLIB_NO_CACHE_ON_UPDATE=1
COPY .openrsi-downloads/ /opt/openrsi-downloads/
COPY dependency-lock.json prepare_dependencies.py /opt/dependency-recipe/
COPY content/problem/resources/upstream/lake-manifest.json /opt/dependency-recipe/upstream-lake-manifest.json
RUN ["python", "/opt/dependency-recipe/prepare_dependencies.py"]
RUN ["python", "-c", "import platform,subprocess,sys; assert sys.version_info[:3] == (3,12,11); assert platform.machine() == 'aarch64'; v=subprocess.check_output(['lean','--version'],text=True); assert v.startswith('Lean (version 4.35.0,'),v; print(v); [subprocess.run([x,'--version'],check=True) for x in ('lake','gcc','make','git','ld')]; subprocess.run(['gcc','-x','c','-','-o','/tmp/toolchain-probe'],input=b'#include <stdint.h>\\nint main(void){return sizeof(uint64_t)!=8;}\\n',check=True); subprocess.run(['/tmp/toolchain-probe'],check=True)"]
COPY content/problem/resources/upstream/ /opt/consensus-upstream/
COPY prepare_libraries.py /opt/dependency-recipe/
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "setup"]
# Separate layers retain successful library batches if a later build times out.
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "0"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "1"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "2"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "3"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "4"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "5"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "6"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "7"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "8"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "9"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "10"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "11"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "12"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "13"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "14"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "15"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "16"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "17"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "18"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "19"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "20"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "21"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "22"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "23"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "24"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "25"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "26"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "27"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "28"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "29"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "30"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "31"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "32"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "33"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "34"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "35"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "36"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "37"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "38"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "39"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "40"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "41"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "42"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "43"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "44"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "45"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "46"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "47"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "48"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "49"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "50"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "51"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "52"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "53"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "54"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "55"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "56"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "57"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "58"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "59"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "60"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "61"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "62"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "63"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "64"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "65"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "66"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "batch", "67"]
RUN ["python", "/opt/dependency-recipe/prepare_libraries.py", "finish"]
# Record installed sizes in the retained build log, before attempting an export.
RUN ["du", "-sk", "/opt/lean", "/opt/consensus-dependencies", "/opt/consensus-template", "/opt/consensus-upstream"]

# Keep prepared layers directly for local development. Copying all of /opt into
# another image duplicates about 15.3 GiB of build-cache storage. Deleted download
# archives remain in earlier layers; publication archive sizing is unqualified.
RUN ["python", "-c", "from pathlib import Path; assert not Path('/opt/openrsi-downloads').exists(); assert Path('/opt/consensus-template/audit-path.json').is_file()"]

# Runtime limits and verification notes must not invalidate library compilation.
COPY environment.json /opt/consensus-dependencies/environment.json
RUN ["python", "-c", "import json; from pathlib import Path; p=Path('/opt/consensus-dependencies'); a=json.loads((p/'environment.json').read_text()); b=json.loads((p/'dependency-lock.json').read_text()); assert a['dependencies'] == b['dependencies'], 'environment dependency declarations differ from dependency-lock.json'"]
