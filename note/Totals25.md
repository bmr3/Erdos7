# Las tres familias posteriores en Lean

Los certificados de esta parte están organizados por factura y por tarifa. La fuente de cada comparación es la pareja formada por la clave y la palabra de 140 posiciones en los archivos originales de VectorA17 a VectorL17. Esas declaraciones, Packed17, Vector17 y AllVectors17 se importan sin cambiar su significado ni renombrarlas.

| Familia | Facturas | Columnas de origen | Vértices por columna | Comparaciones |
|---|---:|---:|---:|---:|
| Intermedia | 209 | 209 | 140 | 29.260 |
| Ordinaria | 1.900 | 1.900 | 140 | 266.000 |
| Secundaria | 107 | 1.502 | 140 | 210.280 |
| Total | 2.216 | 3.611 |  | 505.540 |

Las 74 columnas secundarias descartadas se comprueban también. Por eso el total supera las 495.180 comparaciones admitidas antes de usar las simetrías de filas.

## Prueba aritmética

Una factura da 41 palabras para la tarifa baja, las 39 tarifas posteriores y la cola, en ese orden. Llamemos B a la suma de sus importes en un vértice. Una palabra adicional propone un techo P para la tarifa alta. La columna aporta su palabra de origen y, si se observa la marca, un techo Y para la tarifa alta en esa marca. En ausencia de marca se toma Y = P. Si C es el coste permitido por la entrada original, el núcleo verifica en cada vértice la desigualdad

    7 B + P + 6 Y ≤ 7 C.

La máscara de cada sumando conserva 40 bits de cada campo de 64. Totals25 demuestra que la suma, la multiplicación por 6 o 7 y la adición de la holgura enmascarada preservan las lecturas sin acarreo. Para la desigualdad se suma la holgura al miembro izquierdo y se comprueba la igualdad con el derecho. El lector ReadTotals25 convierte una propuesta binaria en literales de Lean usando exclusivamente constructores de datos. Cada lote generado exige un término de prueba con decide +kernel. La igualdad de las listas de origen con la proyección de las entradas reales de AllVectors17 se prueba asimismo en el kernel. Cambiar la clave o el coste original en una propuesta rompe esa igualdad.

Majorize25 formaliza el máximo sobre las 280 marcas y la reducción al comprobar cada importe candidato por separado. Para importes reales b, p, y con y ≤ p, si b ≤ B, p ≤ P e y ≤ Y, el núcleo deduce

    b + p − ⌊6 (p − y) / 7⌋ ≤ C.

Para las filas directas se comprueba que no hay crédito y que cada factura tiene una sola columna. En la familia secundaria la clave se descompone en dirección de grupo y posición módulo 280. Se comprueba la aridad 1 o 280 y la coincidencia del indicador sin crédito con la aridad 1 y el centinela 280. Para las demás posiciones, la marca utilizada en la implicación es el índice de la columna de una factura de aridad 280 o la marca fija de una factura unitaria.

En el espacio de nombres OddCoverTotals25, actualMiddle, actualMain y actualLeaf proporcionan a cada entrada real una factura comprobada y un criterio suficiente. El importe permitido en sus conclusiones se lee con OddCoverPacked.slot (OddCoverVectors.cost a.packed) v, exactamente la expresión de cap en Inner17 al sustituir v por el código del vértice.

## Premisas restantes

El programa export25.py obtiene los candidatos de los motores de later24.py. Registra por separado los importes de cada tarifa tras las mejoras y conserva los techos crudos cuando el refinamiento termina antes. El teorema de cada lote establece la aritmética de esas cifras. Para aplicar las implicaciones a Later21 aún hay que identificar las funciones de cada registro con los precios y la geometría originales, y demostrar las cotas espaciales de las tarifas individuales. Los máximos de la lista en Majorize25 se refieren a la función de marcas que se suministre. La generación mediante C++ y NumPy no aporta por sí misma esa identificación. Estos resultados permiten utilizar la ruta directa de Later18 sin agrupar las filas ordinarias, sujeto a esas premisas.

## Reproducción

Desde la raíz del repositorio, con Lean 4.28.0, Bash, Python 3.10 o posterior, NumPy, tar y xz en Linux, ejecutar el programa siguiente.

~~~bash
JOBS=2 bash exact/verify_totals25.sh
~~~

El programa usa una carpeta temporal para las bibliotecas, 48 lotes de propuestas, tres módulos de enlace y los objetos Lean. Se necesitan varios cientos de MB de espacio temporal. REPLAY=1 añade la repetición en un entorno nuevo con leanchecker. Los datos de los archivos binarios no se aceptan como axiomas.

Con la variable opcional DIRECT25 se puede indicar la ruta del programa de comprobaciones geométricas. Al terminar la fase aritmética el programa elegido recibe el directorio temporal y el valor original de LEAN_PATH.

El modo predeterminado lee los 48 certificados adjuntos y verifica sus hashes antes de compilar. Para regenerarlos con Python y C++17 se puede usar `REGENERATE25=1 JOBS=2 bash exact/verify_totals25.sh`. En ambos modos Lean comprueba el contenido de los certificados.
