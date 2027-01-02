# Dos comparaciones geométricas directas

El alcance numérico es una tarifa baja en dos vértices. Cada comparación abarca las 108 capas, con 140 posiciones internas por capa. La misma celda distinguida se mantiene en toda la suma. La tarifa por celda es el redondeo superior de `216196296 × w × (n−2)₊ / 1000`, con los pesos centrales del bloque de 30 bits.

| Familia | Clave | Forma, marca, principal, vértice | Cota baja | Coste de la coordenada en Vector17 |
|---|---:|---|---:|---:|
| Intermedia | 73107 | 1, 242, 27, 22 | 3042923110 | 12824846258 |
| Ordinaria | 143829 | 3, 187, 49, 39 | 1989939193 | 9120124813 |

## Demostraciones

* `grid_eq` en el espacio de nombres `OddDirect25` identifica el máximo de `OddCoverInteger.refined` sumado con redondeos por capa con `secondSum`. La prueba establece la correspondencia para las seis formas y las 280 marcas. `Reference25.lean` conserva las definiciones de `Inc16` y `Choices16` junto a las definiciones aisladas de `EnvelopeDefs23`. Esta ruta se compila aparte del desarrollo histórico para evitar duplicar nombres.
* `Factor25.lean` demuestra en `geometric_eq` que `secondSum` coincide con la expresión por filas, columnas y bloques de la etapa cero, con los numeradores y denominadores de `Layer16`. También controla el caso especial de la segunda capa ternaria y la restricción de los precios a las celdas activas.
* `complete` deriva la desigualdad de las comprobaciones de cada franja y de la suma de topes por celda. `Emit25.py` propone topes enteros para el caso ordinario. Lean calcula todas las desigualdades mediante `decide +kernel`. Se comprueban los 108 × 140 × 16 casos con el máximo de los saltos restantes dentro de cada uno. El término `tightPaid` conserva la celda exterior común.
* `envelope` reduce las capas de tarifa uniforme a seis pruebas afines. Los anclajes son `min u 2` y `min v 1`. El caso `u = 1` se trata por separado. La prueba controla las pendientes, los saltos y la suma de los redondeos. `middlePaid` aplica esta reducción a la fila intermedia.
* `middleLinked` y `tightLinked` identifican las claves, la columna completa y la descomposición de la coordenada en el registro de `Totals25`. Reemplazan la primera partida por la cota geométrica. Las versiones `middleGeometricPaid` y `tightGeometricPaid` dejan libre la alternativa gruesa del mínimo. `others` conserva las otras 40 tarifas y la cola del registro como cifras dadas. Es preciso justificar geométricamente esas cifras y cubrir los demás vértices para cerrar la comparación global.

El peso ordinario proviene de `Ordinary2Reserve13.part3`, índice 18 desde cero. El caso intermedio usa 1000 en todos los centros. Las instancias incluyen explícitamente los pesos y la tasa. La identificación con el generador histórico completo de tarifas queda pendiente.

## Reproducción

Con Lean 4.28.0, Python 3 y las utilidades habituales de GNU se ejecuta `bash check_direct25.sh` en este directorio. El proceso reconstruye los ficheros generados en un directorio temporal y contrasta `GENERATED.sha256`. `JOBS` selecciona el paralelismo de las 12 franjas. `MIDDLE_ONLY=1` ejecuta sólo la parte intermedia. Para incluir la equivalencia con los máximos sobre `Finset`, usar `GRID25=1` con Mathlib 4.28.0 y sus dependencias compiladas en rutas absolutas en `LEAN_PATH`.

Para los enlaces con los registros, el guion acepta como primer argumento el directorio de los módulos compilados de `Totals25`. También se puede fijar `DIRECT25` a la ruta absoluta de `check_direct25.sh` al ejecutar `exact/verify_totals25.sh`. Este último facilita los módulos temporales antes de eliminarlos.
